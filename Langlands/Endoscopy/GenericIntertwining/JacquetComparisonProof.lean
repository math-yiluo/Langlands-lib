import Langlands.Endoscopy.GenericIntertwining.JacquetComparisonStatement
import Langlands.Representation.Whittaker.Transport

/-! # Proof of the single-section comparison of Jacquet functionals

Both functionals at zero take the value `b 0 = b' 0` on the test section, by
`JacquetCell.Continues.eval_zero`. The pullback of `Ω 0` along the induced map
of `e` is a scalar multiple of the nonzero `Ω' 0`, and the test section forces
the scalar to be one.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v v'

/-- Two Jacquet functionals at zero that agree with a nonzero value on one
section agree on a line of Whittaker functionals. -/
theorem jacquetComparison : JacquetComparisonStatement.{u, v, v'} := by
  intro G _ _ _ _ _ V _ _ V' _ _ U c χ D K K' π π' ω ω' Ω Ω' S A S' A' e f f' b b'
    h h' hdim hf hf' h0 hb hb' hi hi' hbb hne
  have hv : (Ω 0).val (f 0) = b 0 := h.eval_zero hf hb hi
  have hv' : (Ω' 0).val (f' 0) = b' 0 := h'.eval_zero hf' hb' hi'
  have hΩ' : Ω' 0 ≠ 0 := by
    intro hz
    apply hne
    rw [← hv', hz]
    rfl
  obtain ⟨a, ha⟩ :=
    (finrank_eq_one_iff_of_nonzero' (Ω' 0) hΩ').mp hdim
      (Whittaker.functionalsComap (D.map e) (Ω 0))
  have hval : a * b' 0 = b' 0 := by
    have := congrArg (fun ℓ : Whittaker.functionals U χ (D.ind (π' 0)) => ℓ.val (f' 0)) ha
    simp only [Whittaker.functionalsComap_apply, Submodule.coe_smul,
      LinearMap.smul_apply, smul_eq_mul] at this
    rw [hv', ← h0, hv, hbb] at this
    exact this
  have ha1 : a = 1 := mul_right_cancel₀ hne (hval.trans (one_mul _).symm)
  have hfun := congrArg Subtype.val ha
  rw [ha1, one_smul] at hfun
  exact hfun.symm

end Langlands.Endoscopy.GenericIntertwining
