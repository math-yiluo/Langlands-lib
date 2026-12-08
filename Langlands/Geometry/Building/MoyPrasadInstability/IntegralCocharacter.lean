import Langlands.Geometry.Building.UnramifiedSplitBoundedPoints
import Langlands.Geometry.Building.UnramifiedUnitFixedNeutralTorus
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.KPMoyPrasadProductGeneration
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace ParahoricBuildingData

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

set_option maxHeartbeats 700000 in
/-- The maximal split torus defining the apartment extends to a closed split
torus in the depth-zero Moy–Prasad model. -/
theorem nonempty_moyPrasadModelIntegralTorusData
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment) :
    Nonempty (UnitFixedIntegralTorusData (P.moyPrasadModel hG hP h x 0) P.i) := by
  let M := P.moyPrasadModel hG hP h x 0
  let K := inertiaFixedField F
  let b := baseMap F K
  let S := (CommGroupScheme.baseChange b).obj P.S
  let A := P.unramifiedApartmentLift.2
  let B := A.buildingData
  let Z := B.centralizerTorus A.centralizer_isTorus
  let f : S ⟶ Z := Additive.ofMul
    (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map P.unramifiedApartmentLift.1.f) ≫
      B.centralizer.s)
  have hf : CommGroupScheme.groupHom f ≫ B.centralizer.j = (GroupScheme.baseChange b).map P.i := by
    change (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map P.unramifiedApartmentLift.1.f) ≫
        B.centralizer.s) ≫ B.centralizer.j = _
    rw [Category.assoc, B.centralizer.comp_eq]
    change (GroupScheme.baseChange b).map (CommGroupScheme.groupHom P.unramifiedApartmentLift.1.f) ≫
      (GroupScheme.baseChange b).map P.unramifiedApartmentLift.1.iT = _
    rw [← Functor.map_comp, P.unramifiedApartmentLift.1.factor]
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1.baseChange b
  have : IsAffineHom S.X.hom := hS.isReductive.isAffineHom
  have : IsAffine S.X.left := isAffine_of_isAffineHom S.X.hom
  have : IsAffine Z.X.left := MaximalUnramified.BuildingData.centralizerTorus_isAffine B
    A.centralizer_isTorus
  obtain ⟨E, hEfin, hEgal, hE⟩ :=
    exists_finiteGaloisSplittingField_inside (SeparableClosure F) Z.toGrp A.centralizer_isTorus
  have hbound :
      (characterValuationKernel (MaximalUnramified.valuation F) S.toGrp).map
        (rationalPoints.map ((GroupScheme.baseChange b).map P.i)) ≤
      M.baseChangeUnramified.integralPoints := by
    rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0]
    rintro _ ⟨s, hs, rfl⟩
    have hs' := split_kernel_le_torusNormIwahori K E (MaximalUnramified.valuation F)
      (intermediateValuation F E) (unramified_unit_norm_surjective F E) S hS hs
    have hz : rationalPoints.map (CommGroupScheme.groupHom f) s ∈
        B.minimalCongruentTorusFiltration A.centralizer_isTorus 0 := by
      rw [B.minimalCongruentTorusFiltration_zero A.centralizer_isTorus,
        B.centralizerTorusFiltration_zero A.centralizer_isTorus E hE]
      have hmap := map_torusNormIwahori_le K E (intermediateValuation F E) f
      exact hmap ⟨s, hs', rfl⟩
    have hmem : rationalPoints.map B.centralizer.j
        (rationalPoints.map (CommGroupScheme.groupHom f) s) ∈
        B.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) 0 :=
      B.torusImage_le_minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) 0 ⟨_, hz, rfl⟩
    rw [← hf]
    have hcomp : rationalPoints.map (CommGroupScheme.groupHom f ≫ B.centralizer.j) s =
        rationalPoints.map B.centralizer.j (rationalPoints.map (CommGroupScheme.groupHom f) s) := by
      change s ≫ ((CommGroupScheme.groupHom f).hom.hom ≫ B.centralizer.j.hom.hom) =
        (s ≫ (CommGroupScheme.groupHom f).hom.hom) ≫ B.centralizer.j.hom.hom
      exact (Category.assoc s (CommGroupScheme.groupHom f).hom.hom B.centralizer.j.hom.hom).symm
    exact hcomp.symm ▸ hmem
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have hv : ∀ a : (fixedFieldIntegers F)ˣ,
      MaximalUnramified.valuation F
        (algebraMap (fixedFieldIntegers F) K (a : fixedFieldIntegers F)) = 1 := by
    intro a
    have ha := (Valuation.valuationSubring.integers (fixedFieldValuation F)).valuation_unit a
    exact ((MaximalUnramified.valuation_isEquiv F).eq_one_iff_eq_one).mpr ha
  obtain ⟨H, j, e, hH, hj, hgen⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_baseChange
      M (fixedFieldIntegers F) K (MaximalUnramified.valuation F) hv
      (fun a ha => (IntegralModel.unramifiedIntegerRange_intersection a).mp ha)
      P.i P.isMaximalSplitTorus.isSplitSubtorus.1 P.isMaximalSplitTorus.isSplitSubtorus.2 hbound
  exact ⟨⟨H, hH, j, hj, e, hgen⟩⟩

/-- An apartment cocharacter lifts to the depth-zero model with the prescribed
generic homomorphism to the ambient group. -/
theorem exists_moyPrasadModelCocharacter
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
    (ν : cocharacterLattice P.S) :
    let M := P.moyPrasadModel hG hP h x 0
    ∃ χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group,
      Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ M.genericIso.hom =
        CommGroupScheme.groupHom ν ≫ P.i := by
  let M := P.moyPrasadModel hG hP h x 0
  let b := Spec.algebraMap ↥𝒪[F] F
  obtain ⟨T⟩ := P.nonempty_moyPrasadModelIntegralTorusData hG hP h x
  obtain ⟨νI, hνI, _⟩ := T.isSplit.existsUnique_baseChangeCocharacter b T.torus
    (CommGroupScheme.groupHom (ν ≫ T.genericIso.inv))
  refine ⟨CommGroupScheme.groupHom νI ≫ T.inclusion, ?_⟩
  rw [Dynamic.baseChangeCocharacter_comp, Category.assoc, hνI]
  change CommGroupScheme.groupHom (ν ≫ T.genericIso.inv) ≫ M.genericTorusMap T.torus T.inclusion =
    CommGroupScheme.groupHom ν ≫ P.i
  rw [T.generic_comm, ← Category.assoc]
  have he : (ν ≫ T.genericIso.inv) ≫ T.genericIso.hom = ν := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun a => CommGroupScheme.groupHom a ≫ P.i) he

end ParahoricBuildingData
end Langlands.Geometry.Building
