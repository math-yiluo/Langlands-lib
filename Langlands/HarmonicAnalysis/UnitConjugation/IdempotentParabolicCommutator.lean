import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicGroup
import Mathlib.GroupTheory.Commutator.Basic

/-! # Upper-corner units are commutators -/

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open scoped commutatorElement

/-- Over a field in which two is nonzero, the upper-corner unit group of any
idempotent lies in the ambient commutator subgroup. -/
def UpperCornerUnitsCommutatorStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A],
    (2 : F) ≠ 0 → ∀ {e : A} (he : IsIdempotentElem e),
      upperCornerUnits F he ≤ commutator Aˣ

theorem upperCornerUnits_le_commutator.{u, v} :
    UpperCornerUnitsCommutatorStatement.{u, v} := by
  intro F _ A _ _ htwo e he
  rintro _ ⟨z, rfl⟩
  obtain ⟨hee, hfe, _, _, hleft, hcross, _, _⟩ := idempotent_mul_rules he
  have hhalf : (2 : F)⁻¹ • (e + e) = e := by
    rw [← two_smul F e, smul_smul, inv_mul_cancel₀ htwo, one_smul]
  let d : Aˣ :=
    { val := 1 + e
      inv := 1 - (2 : F)⁻¹ • e
      val_inv := by
        rw [mul_sub, mul_one, Algebra.mul_smul_comm, add_mul, one_mul, hee,
          hhalf, add_sub_cancel_right]
      inv_val := by
        rw [sub_mul, one_mul, Algebra.smul_mul_assoc, mul_add, mul_one, hee,
          hhalf, add_sub_cancel_right] }
  let n := upperCornerUnit F he z.toAdd
  have hl : e * (z.toAdd : A) = z.toAdd := by
    obtain ⟨w, hw⟩ := z.toAdd.property
    rw [← hw, cornerProjection_apply]
    simp only [mul_assoc, hleft]
  have hr : (z.toAdd : A) * e = 0 := by
    obtain ⟨w, hw⟩ := z.toAdd.property
    rw [← hw, cornerProjection_apply]
    simp only [mul_assoc, hfe, mul_zero]
  have hz : (z.toAdd : A) * z.toAdd = 0 := by
    obtain ⟨w, hw⟩ := z.toAdd.property
    rw [← hw, cornerProjection_apply]
    simp only [mul_assoc, hcross, mul_zero]
  have hdn : d * n = n * n * d := by
    apply Units.ext
    change (1 + e) * (1 + (z.toAdd : A)) =
      (1 + (z.toAdd : A)) * (1 + (z.toAdd : A)) * (1 + e)
    simp only [mul_add, add_mul, one_mul, mul_one, hl, hr, hz, add_zero]
    abel
  have hcomm : ⁅d, n⁆ = n := by
    rw [commutatorElement_def, hdn]
    simp [mul_assoc]
  change n ∈ commutator Aˣ
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top d) (Subgroup.mem_top n)

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
