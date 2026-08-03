/- Soundness probe: derive False from samplerDistGen_exists.

   Idea: even though `rand_bytes` is an opaque axiom, `samplers.fill_bytes buf`
   is still one fixed value of the inductive `Result` type, so it is provably
   `ok v`, `fail e`, or `div`. Case-split on which:
     - `ok v`:          constraint (i) forces its law to be the point mass at `v`
                        (positive at exactly one outcome);
     - `fail e` / `div`: constraint (ii) forces its law to be zero everywhere
                        (`fail >>= g = fail`, so no mass ever reaches a continuation).
   Constraint (iii) instead demands mass 1/256 at BOTH `Ok 0` and `Ok 1` —
   impossible for a point mass or the zero distribution. Contradiction. -/
import src.core.primitives.semantics

open Aeneas Aeneas.Std Result ControlFlow
open OpenDP SLang PMF ENNReal
open OpenDP.Core.Semantics OpenDP.Core.Bytes

/-- A one-byte buffer. -/
def oneByte : Slice Std.U8 := ⟨[0#u8], by scalar_tac⟩

lemma oneByte_len : oneByte.length = 1 := rfl

/-- Uniform mass on a 1-byte draw at k<256 is 1/256, in particular nonzero. -/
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

theorem samplerDistGen_exists_false : False := by
  obtain ⟨f, hpure, hbind, hfill, _hlen, _hloop⟩ := samplerDistGen_exists
  have h0 := hfill oneByte 0
  have h1 := hfill oneByte 1
  rw [oneByte_len] at h0 h1
  have u0 : (uniformByteNatPMF 1 0 : ENNReal) ≠ 0 := uniform_one_pos 0 (by norm_num)
  have u1 : (uniformByteNatPMF 1 1 : ENNReal) ≠ 0 := uniform_one_pos 1 (by norm_num)
  -- f of any `fail`/`div` program has zero mass at (Ok 0): force via bind with a
  -- continuation that lands elsewhere.
  have hfail : ∀ (e : Error),
      f B₀ (fail e) (core.result.Result.Ok 0) = 0 := by
    intro e
    have hb := hbind Unit B₀ (fail e) (fun _ => ok (core.result.Result.Ok 1))
    have hlhs : (fail e : Result Unit) >>= (fun _ => ok (core.result.Result.Ok 1))
        = (fail e : Result B₀) := rfl
    rw [hlhs] at hb
    have := congrFun hb (core.result.Result.Ok 0)
    rw [this]
    simp [SLang.probBind, hpure]
  have hdiv : f B₀ (div) (core.result.Result.Ok 0) = 0 := by
    have hb := hbind Unit B₀ div (fun _ => ok (core.result.Result.Ok 1))
    have hlhs : (div : Result Unit) >>= (fun _ => ok (core.result.Result.Ok 1))
        = (div : Result B₀) := rfl
    rw [hlhs] at hb
    have := congrFun hb (core.result.Result.Ok 0)
    rw [this]
    simp [SLang.probBind, hpure]
  -- Case on the actual value of the fill_bytes call. The bind-on-constructor
  -- reductions are definitional, so we re-type the hypotheses by ascription
  -- instead of rewriting inside the do-block.
  cases hc : samplers.fill_bytes oneByte with
  | ok pair =>
    obtain ⟨r, s⟩ := pair
    rw [hc] at h0 h1
    cases r with
    | Ok u =>
      have h0' : f B₀ (ok (core.result.Result.Ok (beBytesToNat s.val)))
          (core.result.Result.Ok 0) = uniformByteNatPMF 1 0 := h0
      have h1' : f B₀ (ok (core.result.Result.Ok (beBytesToNat s.val)))
          (core.result.Result.Ok 1) = uniformByteNatPMF 1 1 := h1
      rw [hpure] at h0' h1'
      simp only [PMF.pure_apply] at h0' h1'
      by_cases c0 : (core.result.Result.Ok 0 : B₀)
          = core.result.Result.Ok (beBytesToNat s.val)
      · by_cases c1 : (core.result.Result.Ok 1 : B₀)
            = core.result.Result.Ok (beBytesToNat s.val)
        · rw [← c1] at c0
          have h01 : (0 : Nat) = 1 := core.result.Result.Ok.inj c0
          exact absurd h01 (by decide)
        · rw [if_neg c1] at h1'
          exact u1 h1'.symm
      · rw [if_neg c0] at h0'
        exact u0 h0'.symm
    | Err e =>
      have h0' : f B₀ (ok (core.result.Result.Err e))
          (core.result.Result.Ok 0) = uniformByteNatPMF 1 0 := h0
      rw [hpure] at h0'
      simp only [PMF.pure_apply] at h0'
      rw [if_neg (by simp)] at h0'
      exact u0 h0'.symm
  | fail e =>
    rw [hc] at h0
    have h0' : f B₀ (fail e) (core.result.Result.Ok 0) = uniformByteNatPMF 1 0 := h0
    rw [hfail e] at h0'
    exact u0 h0'.symm
  | div =>
    rw [hc] at h0
    have h0' : f B₀ div (core.result.Result.Ok 0) = uniformByteNatPMF 1 0 := h0
    rw [hdiv] at h0'
    exact u0 h0'.symm

#print axioms samplerDistGen_exists_false
