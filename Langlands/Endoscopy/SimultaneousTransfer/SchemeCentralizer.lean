import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.HomConjugacy

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration

/-- The image of a normal subgroup gives the same coset set inside the range,
with normality allowing us to use the orbital convention for cosets. -/
private theorem quotientOfRange {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (N : Subgroup A) (hN : N.Normal) :
    Nonempty (LeftQuotient ((N.map f).subgroupOf f.range) ≃ A ⧸ N) := by
  refine ⟨Equiv.symm (Quotient.congr (MonoidHom.ofInjective hf).toEquiv ?_)⟩
  intro x y
  rw [QuotientGroup.leftRel_apply, QuotientGroup.rightRel_apply]
  change x⁻¹ * y ∈ N ↔ f y * (f x)⁻¹ ∈ N.map f
  rw [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem hf, hN.mem_comm_iff]

/-- A represented fixed subgroup in the rational chart recovers the full
stabilizer and the quotient by the points of its algebraic identity component. -/
theorem schemeCentralizer : SchemeCentralizerStatement := by
  intro F _ G θ p Z _ _ i hi C
  have hr : (rationalPoints.map i).range = C := by
    change (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = C
    rw [hi.2]
    apply Subgroup.ext
    intro x
    rw [mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
      ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    change p * (rationalPoints.mapEquiv θ x) * p⁻¹ = x ↔
      x⁻¹ * p * (rationalPoints.mapEquiv θ x) = p
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]
  have hn : neutralPoints i = (IdentityComponent.rationalIdentitySubgroup Z).map
      (rationalPoints.map i) := by
    have hc : rationalPoints.map (identityComponentι Z ≫ i) =
        (rationalPoints.map i).comp (rationalPoints.map (identityComponentι Z)) := by
      apply MonoidHom.ext
      intro z
      exact (Category.assoc z (identityComponentι Z).hom.hom i.hom.hom).symm
    rw [neutralPoints, hc, MonoidHom.range_comp]
    rfl
  have hinj : Function.Injective (rationalPoints.map i) := by
    have : Mono i.hom.hom := hi.1
    intro x y h
    exact (cancel_mono i.hom.hom).mp h
  refine ⟨hr, ?_⟩
  rw [← hr, hn]
  exact ⟨Subgroup.map_le_range _ _,
    quotientOfRange _ hinj _ (IdentityComponent.normal_rationalIdentitySubgroup Z)⟩

end Langlands.Endoscopy.SimultaneousTransfer
