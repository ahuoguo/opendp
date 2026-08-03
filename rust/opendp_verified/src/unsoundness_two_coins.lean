/- # Soundness issue

   `rand_bytes` is opaque but deterministic: it is one fixed value, so two
   sequential "coin flips" always return the same bytes. Each coin is the
   first bit (parity) of a fresh uniform byte. The program
   `twoCoins` flips two coins and (when both succeed) reports whether they
   are equal. Referential transparency - both mentions of `draw` denote the
   same fixed value, so the flips can never disagree - makes `Ok false`
   impossible: its probability is 0. Constraints (ii)+(iii) instead treat the two flips as
   independent fair coins, which disagree with probability 1/2. The proof
   only needs `> 0`, so it keeps a single disagreeing trajectory
   (byte 0 then byte 1), of mass 1/256². -/
import src.core.primitives.semantics

open Aeneas Aeneas.Std Result ControlFlow
open OpenDP SLang PMF ENNReal
open OpenDP.Core.Semantics OpenDP.Core.Bytes

namespace TwoCoins

/-- A one-byte buffer. -/
def oneByte : Slice Std.U8 := ⟨[0#u8], by scalar_tac⟩

lemma oneByte_len : oneByte.length = 1 := rfl

/-- Uniform mass on a 1-byte draw at k < 256 is 1/256, in particular nonzero. -/
lemma uniform_one_pos (k : Nat) (hk : k < 256) :
    (uniformByteNatPMF 1 k : ENNReal) ≠ 0 := by
  have h : (uniformByteNatPMF 1 k : ENNReal) = 1 / ((256 : Nat) : ENNReal) := by
    show (UniformSample_PMF ⟨byteRadix ^ 1, _⟩) k = _
    have : (UniformSample_PMF ⟨byteRadix ^ 1, pow_pos (by decide) 1⟩) k
        = UniformSample ⟨byteRadix ^ 1, pow_pos (by decide) 1⟩ k := rfl
    rw [this, UniformSample_apply]
    · norm_num [byteRadix]
    · simpa [byteRadix] using hk
  rw [h]
  simp

abbrev B₀ := core.result.Result Nat error.Error
abbrev BB := core.result.Result Bool error.Error

/-- One byte-draw: exactly the program whose law clause (iii) pins as uniform. -/
noncomputable def draw : Result B₀ :=
  do let pair ← samplers.fill_bytes oneByte
     match pair.1 with
     | core.result.Result.Ok _ =>
         ok (core.result.Result.Ok (beBytesToNat pair.2.val))
     | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- Continuation for the second coin: compare its first bit with the first coin's. -/
def cont2 (k1 : Nat) : B₀ → Result BB
  | core.result.Result.Ok k2 => ok (core.result.Result.Ok (decide (k1 % 2 = k2 % 2)))
  | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- Continuation for the first coin: flip the second and compare bits. -/
noncomputable def cont1 : B₀ → Result BB
  | core.result.Result.Ok k1 => draw >>= cont2 k1
  | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- Flip two fair coins (first bit of a byte each); if both succeed, return
whether they are equal. -/
noncomputable def twoCoins : Result BB := draw >>= cont1

theorem twoCoins_false : False := by
  obtain ⟨f, hpure, hbind, hfill, _hlen, _hloop⟩ := samplerDistGen_exists
  -- Clause (iii): each single draw is uniform, so it hits 0 and 1 with mass 1/256.
  have hd0 : f B₀ draw (core.result.Result.Ok 0) = uniformByteNatPMF 1 0 := hfill oneByte 0
  have hd1 : f B₀ draw (core.result.Result.Ok 1) = uniformByteNatPMF 1 1 := hfill oneByte 1
  have u0 : (uniformByteNatPMF 1 0 : ENNReal) ≠ 0 := uniform_one_pos 0 (by norm_num)
  have u1 : (uniformByteNatPMF 1 1 : ENNReal) ≠ 0 := uniform_one_pos 1 (by norm_num)
  -- ===== Semantic side: Pr[Ok false] ≥ Pr[first = 0] · Pr[second = 1] > 0. =====
  have hpos : 0 < f BB twoCoins (core.result.Result.Ok false) := by
    have hP : f BB twoCoins =
        SLang.probBind (f B₀ draw) (fun v => f BB (cont1 v)) :=
      hbind B₀ BB draw cont1
    have hQ : f BB (cont1 (core.result.Result.Ok 0)) =
        SLang.probBind (f B₀ draw) (fun v => f BB (cont2 0 v)) :=
      hbind B₀ BB draw (cont2 0)
    -- second byte = 1 (odd) against first byte = 0 (even): bits differ, `false`
    have hterm : f BB (cont2 0 (core.result.Result.Ok 1))
        (core.result.Result.Ok false) = 1 := by
      have h : f BB (ok (core.result.Result.Ok false))
          (core.result.Result.Ok false) = 1 := by
        rw [hpure]; simp [PMF.pure_apply]
      exact h
    -- inner draw: keep only the summand r2 = Ok 1
    have hinner : (uniformByteNatPMF 1 1 : ENNReal) ≤
        f BB (cont1 (core.result.Result.Ok 0)) (core.result.Result.Ok false) := by
      rw [hQ]
      show _ ≤ ∑' v : B₀, f B₀ draw v * f BB (cont2 0 v) (core.result.Result.Ok false)
      calc (uniformByteNatPMF 1 1 : ENNReal)
          = f B₀ draw (core.result.Result.Ok 1) *
            f BB (cont2 0 (core.result.Result.Ok 1)) (core.result.Result.Ok false) := by
            rw [hd1, hterm, mul_one]
        _ ≤ _ := ENNReal.le_tsum (core.result.Result.Ok 1)
    -- outer draw: keep only the summand r1 = Ok 0
    have houter : (uniformByteNatPMF 1 0 : ENNReal) * (uniformByteNatPMF 1 1 : ENNReal) ≤
        f BB twoCoins (core.result.Result.Ok false) := by
      rw [hP]
      show _ ≤ ∑' v : B₀, f B₀ draw v * f BB (cont1 v) (core.result.Result.Ok false)
      calc (uniformByteNatPMF 1 0 : ENNReal) * (uniformByteNatPMF 1 1 : ENNReal)
          ≤ f B₀ draw (core.result.Result.Ok 0) *
            f BB (cont1 (core.result.Result.Ok 0)) (core.result.Result.Ok false) := by
            rw [hd0]; exact mul_le_mul' le_rfl hinner
        _ ≤ _ := ENNReal.le_tsum (core.result.Result.Ok 0)
    exact lt_of_lt_of_le (ENNReal.mul_pos u0 u1) houter
  -- ===== Deterministic side: the two coins are the SAME value, so Pr[Ok false] = 0. =====
  have hzero : f BB twoCoins (core.result.Result.Ok false) = 0 := by
    cases hc : samplers.fill_bytes oneByte with
    | ok pair =>
      obtain ⟨r, s⟩ := pair
      cases r with
      | Ok u =>
        -- both flips return the SAME byte value k₀ = beBytesToNat s.val
        have hdraw : draw = ok (core.result.Result.Ok (beBytesToNat s.val)) := by
          unfold draw; rw [hc]; rfl
        have htc : twoCoins = ok (core.result.Result.Ok true) := by
          show draw >>= cont1 = _
          rw [hdraw]
          show draw >>= cont2 (beBytesToNat s.val) = _
          rw [hdraw]
          show ok (core.result.Result.Ok
            (decide (beBytesToNat s.val % 2 = beBytesToNat s.val % 2))) = _
          simp
        rw [htc, hpure]
        simp [PMF.pure_apply]
      | Err e =>
        have hdraw : draw = ok (core.result.Result.Err e) := by
          unfold draw; rw [hc]; rfl
        have htc : twoCoins = ok (core.result.Result.Err e) := by
          show draw >>= cont1 = _
          rw [hdraw]; rfl
        rw [htc, hpure]
        simp [PMF.pure_apply]
    | fail e =>
      have hdraw : draw = fail e := by unfold draw; rw [hc]; rfl
      have htc : twoCoins = (fail e : Result BB) := by
        show draw >>= cont1 = _
        rw [hdraw]; rfl
      rw [htc]
      -- (ii) with a constant continuation elsewhere forces zero mass on `fail`
      have hb := hbind Unit BB (fail e) (fun _ => ok (core.result.Result.Ok true))
      have hlhs : (fail e : Result Unit) >>= (fun _ => ok (core.result.Result.Ok true))
          = (fail e : Result BB) := rfl
      rw [hlhs] at hb
      rw [congrFun hb (core.result.Result.Ok false)]
      simp [SLang.probBind, hpure]
    | div =>
      have hdraw : draw = div := by unfold draw; rw [hc]; rfl
      have htc : twoCoins = (div : Result BB) := by
        show draw >>= cont1 = _
        rw [hdraw]; rfl
      rw [htc]
      have hb := hbind Unit BB div (fun _ => ok (core.result.Result.Ok true))
      have hlhs : (div : Result Unit) >>= (fun _ => ok (core.result.Result.Ok true))
          = (div : Result BB) := rfl
      rw [hlhs] at hb
      rw [congrFun hb (core.result.Result.Ok false)]
      simp [SLang.probBind, hpure]
  exact (ne_of_gt hpos) hzero

end TwoCoins

#print axioms TwoCoins.twoCoins_false
