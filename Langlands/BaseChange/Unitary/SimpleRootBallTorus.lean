import Langlands.BaseChange.Unitary.SimilitudeAdjointTwistProof
import Langlands.BaseChange.Unitary.RationalBorelWeylWeights
import Langlands.GroupScheme.IntegralModel.SplitTorusBoundedPoints
import Langlands.GroupScheme.IntegralModel.UnramifiedGenericSplitTorus
import Langlands.GroupScheme.Torus.HenselianSplitRank
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Extending the specified split torus over the valuation ring -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

section Extension

private local instance : Algebra ↥𝒪[k] (fixedFieldIntegers k) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation k) (vA := fixedFieldValuation k)

private local instance : IsScalarTower ↥𝒪[k] (fixedFieldIntegers k) (inertiaFixedField k) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation k) (vA := fixedFieldValuation k)

private theorem torus_kernel_integral (M : RationalBorelModel k B) :
    characterValuationKernel (MaximalUnramified.valuation k)
      (baseChanged k (inertiaFixedField k) M.torus.toGrp) ≤
      M.torusModel.baseChangeUnramified.integralPoints := by
  have hL : IsConnectedReductive M.torus.toGrp :=
    M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  have hspecial : IsTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[k] 𝓀[k])).obj M.torusModel.group) :=
    (M.integralTorus_isTorus.baseChange (Spec.algebraMap ↥𝒪[k] 𝓀[k])).isTorus
  obtain ⟨I, hI, e, he, hiso⟩ :=
    M.torusModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified hL hspecial
  let := Fintype.ofFinite I
  let Z := M.torusModel.baseChangeUnramified
  let f := Z.genericSplitTorusHom e
  let v := MaximalUnramified.valuation k
  intro x hx
  let t := rationalPoints.map (inv f) x
  have ht : t ∈ characterValuationKernel v (SplitIntegralPinning.coordTorus (inertiaFixedField k) I).toGrp :=
    map_characterValuationKernel_le v (inv f) ⟨x, hx, rfl⟩
  have hval := (Z.genericSplitTorusValue_mem_integralPoints_iff e he
    (fun j => torusCharEval (SplitIntegralPinning.coordTorus (inertiaFixedField k) I)
      (splitTorus.proj _ I j) t)).2 fun j =>
    IntegralModel.exists_units_map_eq_of_valuation_eq_one
      (MaximalUnramified.valuation_le_one_iff_mem_range (F := k)) _
      ((mem_characterValuationKernel.mp ht) (splitTorus.proj _ I j))
  rw [IntegralModel.genericSplitTorusValue, ← SplitIntegralPinning.eq_pointsEquiv_symm_torusCharEval] at hval
  change (x ≫ (inv f).hom.hom) ≫ f.hom.hom ∈ Z.integralPoints at hval
  rwa [Category.assoc, ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.comp_id] at hval

/-- The extension is taken inside the given integral torus. -/
theorem exists_split_extension :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k]))) (j : S.toGrp ⟶ M.model.group)
      (e : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj S ≅ D.split),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup j ∧
        M.model.genericHom j = CommGroupScheme.groupHom e.hom ≫ D.splitInclusion := by
  have hv (a : (fixedFieldIntegers k)ˣ) :
      MaximalUnramified.valuation k
        (algebraMap (fixedFieldIntegers k) (inertiaFixedField k) (a : fixedFieldIntegers k)) = 1 :=
    (MaximalUnramified.valuation_isEquiv k).eq_one_iff_eq_one.mpr
      ((Langlands.LocalGalois.Separable.isUnit_iff_eq_one (fixedFieldValuation k)
        (a : fixedFieldIntegers k)).mp a.isUnit)
  have hc : IsClosedSubgroup D.splitToTorus :=
    IsClosedSubgroup.of_comp M.isBorelPair.2.2.1 D.maximalSplit.1.2
  let : Algebra 𝓀[k] (IsLocalRing.ResidueField (fixedFieldIntegers k)) :=
    (residueToFixedField k).toAlgebra
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers k)) :=
    (fixedFieldResidueIsAlgClosure k).isAlgClosed
  obtain ⟨S, j, e, hS, hj, hgen⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_baseChange
      M.torusModel (fixedFieldIntegers k) (inertiaFixedField k)
      (MaximalUnramified.valuation k) hv
      (fun x hx => (IntegralModel.unramifiedIntegerRange_intersection x).mp hx)
      D.splitToTorus D.isSplitTorus_split hc
      ((map_characterValuationKernel_le _ _).trans (torus_kernel_integral M))
  refine ⟨S, j ≫ M.torusModelHom.hom, e, hS, hj.comp M.integralTorus_closed, ?_⟩
  change (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).map (j ≫ M.torusModelHom.hom) ≫
    M.model.genericIso.hom = _
  rw [Functor.map_comp, Category.assoc, M.torusModelHom.generic_comm, ← Category.assoc]
  change M.torusModel.genericTorusMap S j ≫ _ = _
  rw [hgen, Category.assoc]
  rfl

end Extension

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
