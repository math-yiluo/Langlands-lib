import Langlands.Endoscopy.Weighted.DiagonalCentralizer
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.GroupScheme.IntegralModel.TowerPoints
import Langlands.GroupScheme.Lie.SubgroupEqualityProof
import Langlands.LocalField.FiniteExtension
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Geometric integral diagonalization at unit Levi discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison LocalField
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 14000

variable {F E : Type u} [Field F] [Field E] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F

namespace GeometricLie

/-- Adjoin the coordinates of a geometric point and a splitting field
for an auxiliary torus. -/
theorem exists_splitting_point [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (x : Points Ω G) {T : GroupScheme (Spec (CommRingCat.of F))} (ht : IsTorus T) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ IsSplitTorus (baseChanged F E T) ∧
      ∃ g : rationalPoints (baseChanged F E G), towerPoint Ω G g = x := by
  classical
  obtain ⟨Q, hq, -, hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside Ω T ht
  let φ := Lie.pointCoordinates G x
  have : Algebra.FiniteType (CommRingCat.of F) (Lie.coordinateAlgebra G) :=
    Lie.coordinateAlgebraFiniteType G
  obtain ⟨s, h⟩ := Algebra.FiniteType.out (R := CommRingCat.of F) (A := Lie.coordinateAlgebra G)
  let D := IntermediateField.adjoin F (φ '' (s : Set _))
  have : FiniteDimensional F D :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsSeparable.isIntegral F y
  let E : IntermediateField F Ω := D ⊔ Q
  refine ⟨E, inferInstance, WeilProductRestriction.isSplitTorus_of_le
    (show Q ≤ E from le_sup_right) hs, ?_⟩
  have hmem : ∀ a, φ a ∈ E := by
    have hle : Algebra.adjoin (CommRingCat.of F) (s : Set (Lie.coordinateAlgebra G)) ≤
        E.toSubalgebra.comap φ := by
      rw [Algebra.adjoin_le_iff]
      intro a ha
      exact (show D ≤ E from le_sup_left) (IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩)
    rw [h] at hle
    exact fun _ => hle trivial
  let φE : Lie.coordinateAlgebra G →ₐ[F] E := φ.codRestrict E.toSubalgebra hmem
  refine ⟨(overField E G).symm ((Lie.pointCoordinates G).symm φE), ?_⟩
  simp only [towerPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [Lie.affineMap_eq_iff, Equiv.apply_symm_apply]
  rfl

variable [Algebra F E] [Algebra E (SeparableClosure F)] [IsScalarTower F E (SeparableClosure F)]

theorem towerPoint_map {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (g : rationalPoints (baseChanged F E G)) :
    towerPoint Ω H (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F E)).map f) g) =
      towerPoint Ω G g ≫ f.hom.hom := by
  simp only [towerPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, overField_map,
    Lie.affineMap_apply, Category.assoc]

omit [Algebra E (SeparableClosure F)] [IsScalarTower F E (SeparableClosure F)] in
private theorem overField_eq (g : rationalPoints (baseChanged F E G)) :
    overField E G g = baseChangeCoeffEquiv F E G g := by
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv F E G E
    (AffineWeil.sectionsCoeffEquiv E (baseChanged F E G) g)).left = _
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]

end GeometricLie

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace GeometricLie

section Integral
open Facet LocalGalois LocalGalois.Separable
attribute [local instance] affineBaseChange splitNormedField splitUltrametric splitComplete
  splitHasExtension splitIntegerAlgebra splitScalarTower
local notation "O" => extensionIntegers F (SeparableClosure F)

set_option maxHeartbeats 460000

private theorem map_integer [Algebra F E] [FiniteDimensional F E] (f : E →ₐ[F] Ω) :
    letI := FiniteExtension.valuativeRel F E
    ∀ z : ↥𝒪[E], f z ∈ Set.range (algebraMap O Ω) := by
    let := FiniteExtension.valuativeRel F E
    intro z
    refine ⟨⟨f z, ?_⟩, rfl⟩
    apply (Valuation.mem_valuationSubring_iff _ _).mpr
    change spectralValuation F Ω (f (z : E)) ≤ 1
    rw [spectralValuation_algHom]
    have hz' : ValuativeRel.valuation E (z : E) ≤ ValuativeRel.valuation E 1 := by
      rw [map_one]
      exact z.property
    rw [← Valuation.Compatible.vle_iff_le] at hz'
    rw [← map_one (spectralValuation F E)]
    exact hz'

private theorem lift_integral [Algebra F E] [FiniteDimensional F E]
    [Algebra E (SeparableClosure F)] [IsScalarTower F E (SeparableClosure F)]
    (M : IntegralModel ↥𝒪[F] F G) (g : rationalPoints (baseChanged F E G)) :
    letI := FiniteExtension.valuativeRel F E
    letI : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
    g ∈ (M.baseChangeValued E).integralPoints →
      rationalTowerExtend F E Ω G g ∈ (M.baseChange O Ω).integralPoints := by
    let := FiniteExtension.valuativeRel F E
    let : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
    intro hg
    have h := (M.mem_baseChangeValued_iff_evaluation E g).mp hg
    have ht := M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates O Ω
      (baseChangeCoeffEquiv F Ω G (rationalTowerExtend F E Ω G g))
    rw [IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply] at ht
    apply ht.mpr
    intro a
    rw [baseChangeCoeffEquiv_rationalTowerExtend]
    erw [G.affinePointEvaluation_map]
    obtain ⟨z, hz⟩ := h a
    rw [← hz]
    exact map_integer (IsScalarTower.toAlgHom F E Ω) z

/-- An integral geometric point of a model, tested on the valuation ring
of the separable closure. -/
def IntegralPoint (M : IntegralModel ↥𝒪[F] F G) (x : Points Ω G) : Prop :=
  ∃ k ∈ (M.baseChange O Ω).integralPoints, overField Ω G k = x

/-- Extending an integral point from a finite extension gives a geometric
integral point of the same model. -/
theorem towerPoint_integral (M : IntegralModel ↥𝒪[F] F G) [Algebra F E] [FiniteDimensional F E]
    [Algebra E (SeparableClosure F)] [IsScalarTower F E (SeparableClosure F)]
    (g : rationalPoints (baseChanged F E G)) :
    letI := FiniteExtension.valuativeRel F E
    letI : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
    g ∈ (M.baseChangeValued E).integralPoints → IntegralPoint M (towerPoint Ω G g) := by
  let := FiniteExtension.valuativeRel F E
  let : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
  intro hg
  refine ⟨_, lift_integral M g hg, ?_⟩
  simp only [towerPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, overField_eq,
    baseChangeCoeffEquiv_rationalTowerExtend]
  rfl

end Integral
end GeometricLie
end Langlands.Endoscopy.Weighted
