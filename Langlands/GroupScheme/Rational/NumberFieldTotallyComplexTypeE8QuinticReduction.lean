import Langlands.FieldTheory.SolvableTwoThreeClosure
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs
import Langlands.GroupScheme.Rational.QuasiSplitTypeE8Splitting
import Langlands.GroupScheme.Rational.SolvablePrimeClosureCocycleDescent
import Langlands.GroupScheme.Reductive.TitsIndexSeparableScalarExtension
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange

/-! # Reduction of quintic vanishing to the solvable `{2,3}`-compositum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open Langlands.FieldTheory

namespace Langlands.GroupScheme

/-- Quintic vanishing for split simply connected groups of type `E₈` over the solvable
`{2,3}`-compositum of a totally complex number field. -/
def TypeE8QuinticVanishingOverSolvableTwoThreeClosureStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
    let C : IntermediateField K (SeparableClosure K) := solvableTwoThreeClosure
    ∀ (G : GroupScheme (Spec (CommRingCat.of C))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → HasSplitMaximalTorus G →
      ∀ (L : Type u) [Field L] [Algebra C L] [FiniteDimensional C L] [IsGalois C L],
        Module.finrank C L = 5 → ∀ ξ : Cocycle G (GaloisCocycle.cover C L), ξ.IsTrivial

/-- Quintic vanishing over the solvable `{2,3}`-compositum descends to the ground field
when quadratic and cubic vanishing hold over totally complex number fields. -/
def NumberFieldTotallyComplexTypeE8QuinticReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
    TypeE8QuinticVanishingOverSolvableTwoThreeClosureStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuinticStatement.{u}

/-- Only scalar extensions of the original number-field cocycles are needed
in the quintic calculation over the solvable `{2,3}`-compositum. -/
def TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
    let C : IntermediateField K (SeparableClosure K) := solvableTwoThreeClosure
    ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
        Module.finrank K L = 5 → ∀ (ξ : Cocycle G (GaloisCocycle.cover K L))
        (M : Type u) [Field M] [Algebra K M] [Algebra C M] [Algebra L M]
        [IsScalarTower K C M] [IsScalarTower K L M] [FiniteDimensional C M] [IsGalois C M],
        Module.finrank C M = 5 →
          (GaloisCocycle.scalarExtension (K := C) (M := M) ξ).IsTrivial

/-- The original cocycle is trivial when its scalar extensions to quintic
covers of the solvable compositum are trivial and the quadratic and cubic
cases hold over the totally complex number fields. -/
def NumberFieldTotallyComplexTypeE8QuinticBaseChangeReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
    TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuinticStatement.{u}

private instance typeE8BaseChangeAffine {K F : Type u} [Field K] [Field F] [Algebra K F]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K F)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

private instance typeE8BaseChangeFiniteType {K F : Type u} [Field K] [Field F] [Algebra K F]
    {G : GroupScheme (Spec (CommRingCat.of K))} [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap K F)).obj G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
  infer_instance

private theorem exists_typeE8_baseChange_data {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8)
    (hsc : IsSimplyConnected G) (habs : IsAbsolutelyAlmostSimple G)
    (hCartan : ∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b))
    (hqs : IsQuasiSplit G) (F : IntermediateField K (SeparableClosure K)) :
    let GF := (GroupScheme.baseChange (algebraBaseMap K F)).obj G
    ∃ (dF : TitsIndexData GF) (eF : dF.Vertex ≃ Fin 8),
      IsSimplyConnected GF ∧ IsAbsolutelyAlmostSimple GF ∧
      (∀ a b, dF.cartan a b = CartanMatrix.E 8 (eF a) (eF b)) ∧ IsQuasiSplit GF := by
  have : Algebra.IsSeparable F (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K F (SeparableClosure K)
  have : IsSepClosure F (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
  let : Algebra F (SeparableClosure F) := (separableClosure F (AlgebraicClosure F)).algebra
  let c : SeparableClosure F ≃ₐ[F] SeparableClosure K :=
    IsSepClosure.equiv F (SeparableClosure F) (SeparableClosure K)
  let X := d.separableScalarExtension F c
  refine ⟨X.index, X.vertices.symm.trans e, (isSimplyConnected_fieldExtension_iff G).mpr hsc,
    habs.baseChange_of_algebraicExtension, ?_, ?_⟩
  · intro a b
    have h := X.cartan_eq (X.vertices.symm a) (X.vertices.symm b)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, hCartan]
    rfl
  · obtain ⟨B, i, hi⟩ := hqs.exists_isGeometricBorelSubgroup
    exact ⟨hqs.isConnectedReductive.baseChange_of_algebraicExtension, _, _,
      hi.baseChange hqs.isConnectedReductive _⟩

private theorem isGalois_adjoin_normal_intermediateField {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] (C L : IntermediateField K Ω) [Normal K L] :
    IsGalois C (IntermediateField.adjoin C (L : Set Ω)) := by
  have : IsGalois C Ω := IsGalois.tower_top_of_isGalois K C Ω
  refine { to_isSeparable := inferInstance, to_normal := ?_ }
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hnorm := (IntermediateField.normal_iff_forall_map_le'.mp (inferInstance : Normal K L))
    (σ.restrictScalars K)
  exact IntermediateField.subset_adjoin C (L : Set Ω) (hnorm ⟨x, hx, rfl⟩)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem numberFieldTotallyComplexTypeE8Quintic_of_solvableTwoThreeBaseChange :
    NumberFieldTotallyComplexTypeE8QuinticBaseChangeReductionStatement.{u} := by
  intro h23 hC K _ _ _ G _ _ d e hsc habs hCartan hqs L _ _ _ _ hL ξ
  let Ω := SeparableClosure K
  let C : IntermediateField K Ω := solvableTwoThreeClosure
  refine GaloisCocycle.isTrivial_of_solvablePrimeClosure_of_baseChangePullback_isTrivial
    (P := fun q => q = 2 ∨ q = 3) ?_ L ξ ?_
  · intro F _ F₁ _ _ _ _ _ hdeg ζ
    have : NumberField F := NumberField.of_module_finite K F
    have : NumberField.IsTotallyComplex F := NumberField.isTotallyComplex_of_algebra K F
    obtain ⟨dF, eF, hscF, habsF, hCartanF, hqsF⟩ :=
      exists_typeE8_baseChange_data d e hsc habs hCartan hqs F
    exact h23 F _ dF eF hscF habsF hCartanF hqsF F₁ hdeg ζ
  · let j : L →ₐ[K] Ω := IsSepClosed.lift
    let E := j.fieldRange
    let eL : L ≃ₐ[K] E := j.equivFieldRange
    have : FiniteDimensional K E := eL.toLinearEquiv.finiteDimensional
    have : IsGalois K E := (AlgEquiv.transfer_galois eL).mp inferInstance
    have hE : Module.finrank K E = 5 := eL.toLinearEquiv.finrank_eq.symm.trans hL
    let M := IntermediateField.adjoin C (E : Set Ω)
    have hM : Module.finrank C M = 5 := by
      rw [← hE]
      exact solvablePrimeClosureDegree K Ω (fun q => q = 2 ∨ q = 3) E
        (hE.symm ▸ Nat.prime_five) (by rw [hE]; decide)
    have : FiniteDimensional C M := Module.finite_of_finrank_pos (by rw [hM]; decide)
    have : IsGalois C M := isGalois_adjoin_normal_intermediateField C E
    let jM : L →ₐ[K] M := j.codRestrict (M.restrictScalars K).toSubalgebra
      (fun x => IntermediateField.subset_adjoin C (E : Set Ω) ⟨x, rfl⟩)
    let : Algebra L M := jM.toAlgebra
    have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (jM.commutes x).symm
    exact GaloisCocycle.isTrivial_baseChange_of_scalarExtension (M := M) ξ
      (hC K G d e hsc habs hCartan hqs L hL ξ M hM)

/-- Vanishing for all split type `E₈` groups over the compositum supplies the
scalar extension input of the number-field reduction. -/
theorem numberFieldTotallyComplexTypeE8Quintic_of_solvableTwoThreeClosure :
    NumberFieldTotallyComplexTypeE8QuinticReductionStatement.{u} := by
  intro h23 hC
  apply numberFieldTotallyComplexTypeE8Quintic_of_solvableTwoThreeBaseChange h23
  intro K _ _ _
  dsimp only
  intro G _ _ d e hsc habs hCartan hqs L _ _ _ _ _ ξ M _ _ _ _ _ _ _ _ hM
  let C : IntermediateField K (SeparableClosure K) := solvableTwoThreeClosure
  obtain ⟨dC, eC, hscC, habsC, hCartanC, hqsC⟩ :=
    exists_typeE8_baseChange_data d e hsc habs hCartan hqs C
  have hsC := quasiSplitTypeE8Splitting C _ dC eC hscC hCartanC hqsC
  exact hC K _ dC eC hscC habsC hCartanC hsC M hM (GaloisCocycle.scalarExtension ξ)

end Langlands.GroupScheme
