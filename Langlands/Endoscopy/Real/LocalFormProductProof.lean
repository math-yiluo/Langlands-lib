import Langlands.Endoscopy.Real.LocalFormProduct
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Cancellation of the stable factors for one family of local forms -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

universe u v i j

/-- The scalar relation for a single globalization in the proof of AGIKMS Lemma E.3.1. -/
theorem localFormProduct : LocalFormProductStatement.{u,v,i,j} := by
  intro A S _ _ F c b hprod hloc
  obtain ⟨x, hx⟩ := hloc.distinguished_nonzero
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hloc.auxiliary_nonzero
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hloc.finite_nonzero
  have hne : F.distinguished.stable x * (∏ a, (F.auxiliary a).stable (y a)) *
      (∏ s, (F.finite s).stable (z s)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr fun a _ => hy a))
      (Finset.prod_ne_zero_iff.mpr fun s _ => hz s)
  have h := hprod x y z
  simp only [hloc.distinguished, hloc.auxiliary, hloc.finite, LinearMap.smul_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h
  rw [mul_mul_mul_comm c _ (b ^ Fintype.card A), mul_assoc (c * b ^ Fintype.card A)] at h
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

end Langlands.Endoscopy.Real
