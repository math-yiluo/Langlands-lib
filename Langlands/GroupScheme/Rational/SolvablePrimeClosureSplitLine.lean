import Langlands.GroupScheme.Descent.FiniteStageHom
import Langlands.FieldTheory.SolvablePrimeClosure
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # Descent of a closed split line from a solvable prime compositum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open Langlands.FieldTheory

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

/-- A closed multiplicative group in an algebraic scalar extension of an
original affine group descends to an actual finite intermediate field. -/
theorem exists_finiteIntermediateField_closedGm
    (K C : Type u) [Field K] [Field C] [Algebra K C] [Algebra.IsAlgebraic K C]
    (H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom H.X.hom]
    [LocallyOfFinitePresentation H.X.hom]
    (μ : (Gm (Spec (CommRingCat.of C))).toGrp ⟶
      (baseChange (algebraBaseMap K C)).obj H) (hμ : IsClosedSubgroup μ) :
    ∃ E : Langlands.AlgebraicGeometry.Picard.FinIntermediateField K C,
      ∃ ν : (Gm (Spec (CommRingCat.of E.1))).toGrp ⟶
        (baseChange (algebraBaseMap K E.1)).obj H, IsClosedSubgroup ν := by
  let S := Spec (CommRingCat.of K)
  let G := (Gm S).toGrp
  let b := algebraBaseMap K C
  let j : (baseChange b).obj G ⟶ (baseChange b).obj H := (Gm.baseChangeIso b).hom ≫ μ
  have hj : IsClosedSubgroup j := hμ.iso_comp (Gm.baseChangeIso b)
  let : IsAffineHom G.X.hom := (isSplitTorus_gm : IsSplitTorus G).isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let D := Descent.FiniteStage.homModel K C j
  let E := D.fieldOfDefinition
  exact ⟨E, (Gm.baseChangeIso (algebraBaseMap K E.1)).inv ≫ D.hom,
    (D.isClosedSubgroup hj).iso_comp (Gm.baseChangeIso (algebraBaseMap K E.1)).symm⟩

private theorem exists_solvablePrimeStage_containing_finite
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {P : ℕ → Prop}
    (D : Langlands.AlgebraicGeometry.Picard.FinIntermediateField K
      (solvablePrimeClosure P : IntermediateField K Ω)) :
    ∃ E : IntermediateField K Ω, IsSolvablePrimeStage P E ∧ Nonempty (D.1 →ₐ[K] E) := by
  let C : IntermediateField K Ω := solvablePrimeClosure P
  let : FiniteDimensional K D.1 := D.2
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K D.1
  let a := IsScalarTower.toAlgHom K D.1 Ω
  let y := a x
  have hgen : K⟮y⟯ = a.fieldRange := by
    change K⟮a x⟯ = a.fieldRange
    rw [← Set.image_singleton, ← adjoin_map K _ a, hx, ← AlgHom.fieldRange_eq_map]
  obtain ⟨E, hE, hy⟩ := exists_solvablePrimeStage_of_finite (P := P)
    (Set.finite_singleton y) (by rintro _ rfl; exact (x : C).2)
  have hDE : a.fieldRange ≤ E := hgen ▸ IntermediateField.adjoin_le_iff.mpr hy
  exact ⟨E, hE, ⟨a.codRestrict E.toSubalgebra fun w => hDE ⟨w, rfl⟩⟩⟩

private theorem exists_closedGm_baseChange_tower
    {K D E : Type u} [Field K] [Field D] [Field E] [Algebra K D] [Algebra K E]
    [Algebra D E] [IsScalarTower K D E]
    (H : GroupScheme (Spec (CommRingCat.of K)))
    (v : (Gm (Spec (CommRingCat.of D))).toGrp ⟶ (baseChange (algebraBaseMap K D)).obj H)
    (hv : IsClosedSubgroup v) :
    ∃ f : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ (baseChange (algebraBaseMap K E)).obj H,
      IsClosedSubgroup f := by
  let b := algebraBaseMap D E
  let e := GaloisPointComparison.towerBaseChangeIso K D E H
  exact ⟨(Gm.baseChangeIso b).inv ≫ (baseChange b).map v ≫ e.hom,
    ((hv.baseChange b).comp_iso e).iso_comp (Gm.baseChangeIso b).symm⟩

/-- A closed multiplicative group that appears over the solvable prime
compositum already appears over a finite Galois stage of the compositum. -/
def SolvablePrimeClosureSplitLineStatement : Prop :=
  ∀ (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (P : ℕ → Prop) (H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom H.X.hom] [LocallyOfFinitePresentation H.X.hom],
    let C : IntermediateField K Ω := solvablePrimeClosure P
    (∃ μ : (Gm (Spec (CommRingCat.of C))).toGrp ⟶
      (baseChange (algebraBaseMap K C)).obj H, IsClosedSubgroup μ) →
    ∃ (E : IntermediateField K Ω), IsSolvablePrimeStage P E ∧
      ∃ ν : (Gm (Spec (CommRingCat.of E))).toGrp ⟶
        (baseChange (algebraBaseMap K E)).obj H, IsClosedSubgroup ν

/-- A primitive generator of the finite field of definition lies in a finite
Galois stage, and the actual homomorphism stays closed upon extension. -/
theorem solvablePrimeClosureSplitLine : SolvablePrimeClosureSplitLineStatement.{u} := by
  intro K Ω _ _ _ _ P H _ _ C h
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨D, v, hv⟩ := exists_finiteIntermediateField_closedGm K C H μ hμ
  obtain ⟨E, hE, ⟨j⟩⟩ := exists_solvablePrimeStage_containing_finite D
  let : Algebra D.1 E := j.toRingHom.toAlgebra
  let : IsScalarTower K D.1 E := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  exact ⟨E, hE, exists_closedGm_baseChange_tower H v hv⟩

end Langlands.GroupScheme
