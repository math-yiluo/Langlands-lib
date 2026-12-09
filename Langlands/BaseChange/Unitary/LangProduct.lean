import Langlands.BaseChange.Unitary.LangProductStatement

/-! # Lang maps for exchange and product automorphisms -/

namespace Langlands.BaseChange.Unitary

open Langlands.GroupTheory (LangSurjective)

/-- Choose a solution in each coordinate of the product. -/
theorem langSurjective_pi : LangSurjectivePiStatement := by
  intro I K _ φ h a
  choose k hk using fun i => h i (a i)
  exact ⟨k, funext hk⟩

/-- Solve one Lang equation in the first factor and recover the other coordinate. -/
theorem langSurjective_exchange : LangSurjectiveExchangeStatement := by
  intro K _ φ ι hc hφ
  have hcomm (x : K) : φ (ι x) = ι (φ x) := congrArg (fun e : MulAut K => e x) hc
  have hsq : langExchangeAut φ ι ^ 2 = MulEquiv.prodCongr φ φ := by
    apply MulEquiv.ext
    intro x
    rw [pow_two]
    change (ι (ι.symm (φ x.1)), ι.symm (φ (ι x.2))) = (φ x.1, φ x.2)
    rw [hcomm, ι.apply_symm_apply, ι.symm_apply_apply]
  refine ⟨hsq, ?_, ?_⟩
  · intro a
    obtain ⟨k, hk⟩ := hφ (a.1 * ι a.2)
    refine ⟨(k, ι.symm (k * a.1)), Prod.ext ?_ ?_⟩
    · change k⁻¹ * ι (ι.symm (k * a.1)) = a.1
      rw [ι.apply_symm_apply, inv_mul_cancel_left]
    · change (ι.symm (k * a.1))⁻¹ * ι.symm (φ k) = a.2
      rw [← map_inv, ← map_mul, mul_inv_rev, mul_assoc, hk,
        inv_mul_cancel_left, ι.symm_apply_apply]
  · rw [hsq]
    intro a
    obtain ⟨x, hx⟩ := hφ a.1
    obtain ⟨y, hy⟩ := hφ a.2
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- The exchange and product assertions together. -/
theorem langProduct : LangProductStatement :=
  ⟨langSurjective_exchange, langSurjective_pi⟩

end Langlands.BaseChange.Unitary
