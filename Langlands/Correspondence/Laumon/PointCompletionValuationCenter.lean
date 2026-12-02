import Langlands.Correspondence.Laumon.CompletionChoiceConjugation
import Langlands.Correspondence.Laumon.FiniteCoverValuationCenter

/-!
# Valuation centers of point completion choices

A point completion choice restricts to a valuation centered at its point on the function field.
When the affine chart has a Dedekind section ring with a nonzero center prime, any valuation
of the separable closure centered over that point is conjugate to the choice's valuation.
-/

universe u

open AlgebraicGeometry

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {z : C}

set_option synthInstance.maxHeartbeats 400000 in
/-- The valuation of a point completion choice restricts to a valuation centered at the point. -/
theorem PointCompletionChoice.isValuationCenter (c : PointCompletionChoice C z) :
    IsValuationCenter z
      (c.datum.sepValuation.comap (algebraMap C.functionField (SeparableClosure C.functionField))) :=
  (isValuationCenter_iff_on_affine c.isAffineOpen ⟨z, c.mem⟩ _).mpr fun a ↦ by
    have h := c.valuation_algebraMap c a
    rw [← Ideal.mem_comap, c.comap_eq] at h
    simpa only [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply Γ(C, c.W)
      C.functionField (SeparableClosure C.functionField)] using h

set_option synthInstance.maxHeartbeats 400000 in
/-- With a Dedekind affine chart and a nonzero center prime, a valuation of the separable
closure centered over the point has the valuation ring of some conjugate of the choice. -/
theorem PointCompletionChoice.exists_algEquiv_of_valuationCenter
    (c : PointCompletionChoice C z) [IsDedekindDomain Γ(C, c.W)]
    (hp : (c.isAffineOpen.primeIdealOf ⟨z, c.mem⟩).asIdeal ≠ ⊥)
    {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
    (w : Valuation (SeparableClosure C.functionField) Δ)
    (hw : IsValuationCenter z
      (w.comap (algebraMap C.functionField (SeparableClosure C.functionField)))) :
    ∃ g : Gal(SeparableClosure C.functionField/C.functionField),
      ∀ a, c.datum.sepValuation (g a) ≤ 1 ↔ w a ≤ 1 := by
  have := functionField_isFractionRing_of_isAffineOpen C c.W c.isAffineOpen
  have := c.isMaximal
  have hchart := (isValuationCenter_iff_on_affine c.isAffineOpen ⟨z, c.mem⟩ _).mp hw
  have hw' (a : Γ(C, c.W)) : w (algebraMap Γ(C, c.W) (SeparableClosure C.functionField) a) ≤ 1 ∧
      (w (algebraMap Γ(C, c.W) (SeparableClosure C.functionField) a) < 1 ↔
        algebraMap Γ(C, c.W) (integralClosure Γ(C, c.W) (SeparableClosure C.functionField)) a ∈
          c.Q) := by
    rw [← Ideal.mem_comap, c.comap_eq,
      IsScalarTower.algebraMap_apply Γ(C, c.W) C.functionField (SeparableClosure C.functionField)]
    exact hchart a
  obtain ⟨r, hrp, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hrQ : algebraMap Γ(C, c.W)
      (integralClosure Γ(C, c.W) (SeparableClosure C.functionField)) r ∈ c.Q := by
    rw [← Ideal.mem_comap, c.comap_eq]
    exact hrp
  obtain ⟨g, hg⟩ := exists_algEquiv_valuation_le_one_iff (K := C.functionField)
    c.datum.sepValuation w c.Q
    (fun b ↦ by rw [c.datum.valuation_apply]; exact c.datum.integral b) hw' hr hrQ
  exact ⟨g.symm, hg⟩

end Langlands.Henniart.Laumon
