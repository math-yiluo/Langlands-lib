import Langlands.BruhatTits.IntegralModels.IntegralOppositeFactorsProof
import Langlands.BruhatTits.IntegralModels.GeneralLinearDepthZero
import Langlands.BruhatTits.IntegralModels.IntegralTorusRootSupport
import Langlands.BruhatTits.IntegralModels.IntegralRootQuotientLifting
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusClause
import Langlands.GroupScheme.IntegralModel.SplitRoot
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.Rational.RootSubgroupRationalNontrivial
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof
import Langlands.GroupScheme.IntegralModel.ResidueSplitTorusGenericLift
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.RelativeGeometry

/-! # Integral opposite-root triples in a model with reductive special fibre -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BruhatTits.IntegralModels

namespace IntegralTorusData

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [HenselianLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {D : RelativeComponentModelData R K G}
  {S : CommGroupScheme (Spec (CommRingCat.of K))} {i : S.toGrp ⟶ G}

private local instance hyperspecialTriple_neutralSmooth : Smooth D.neutral.group.X.hom :=
  D.neutral_smooth

private local instance hyperspecialTriple_specialAffine :
    IsAffineHom D.neutral.specialFibre.X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd D.neutral.group.X.hom
    (IntegralModel.residueBaseMap R))
  infer_instance

private local instance hyperspecialTriple_specialSmooth :
    Smooth D.neutral.specialFibre.X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd D.neutral.group.X.hom
    (IntegralModel.residueBaseMap R))
  infer_instance

/-- Every relative root of the generic torus has an integral section of the
neutral model in its root group whose reduction is not the identity. -/
theorem exists_integral_rootPoint_reduction_ne_one (T : IntegralTorusData D S i)
    (hT : IsSplitTorus T.torus.toGrp) {a : characterLattice S} (ha : a ∈ relativeRoots i) :
    ∃ x : D.neutral.integralSections,
      D.neutral.integralPointMap x ∈ rootGroupPoints i a ∧ D.neutral.reduction x ≠ 1 := by
  let χ := (T.genericCharacterEquiv hT).symm a
  have hχa : T.genericCharacter χ = a :=
    (T.genericCharacterEquiv hT).apply_symm_apply a
  have hχ : χ ≠ 0 := by
    intro h
    apply ha.1
    have he := (T.genericCharacterEquiv hT).apply_symm_apply a
    change T.genericCharacterEquiv hT χ = a at he
    rw [h, AddEquiv.map_zero] at he
    exact he.symm
  have hχs : T.specialCharacter χ ∈ relativeRoots T.specialFibreInclusion :=
    (T.mem_relativeRoots_specialCharacter_iff hT χ).mpr (by rw [hχa]; exact ha)
  let M := IntegralModel.SplitRoot.model D.neutral hT T.inclusion χ hχ
  let j : M.Hom D.neutral
      (IntegralModel.SplitRoot.genericHom D.neutral hT T.inclusion χ hχ) :=
    IntegralModel.SplitRoot.inclusion D.neutral hT T.inclusion χ hχ
  have hrep : (RelativeRoot.subgroup T.specialFibreInclusion
      (T.specialCharacter χ)).IsRepresentedBy j.specialFibreMap := by
    have hp := (IntegralModel.SplitRoot.integral_properties
      D.neutral hT T.inclusion χ hχ).1.baseChange (IntegralModel.residueBaseMap R)
    rw [← RelativeRoot.subgroup_baseChange] at hp
    exact hp
  obtain ⟨v, hv, hv1⟩ := RelativeRoot.exists_rootPoint_actual
    (hT.baseChange (IntegralModel.residueBaseMap R)) T.specialFibreInclusion hχs
  rw [← hrep.2] at hv
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hv
  obtain ⟨z, hz⟩ := M.reduction_surjective
    (IntegralModel.SplitRoot.model_isSmooth D.neutral hT T.inclusion χ hχ) w
  refine ⟨rationalPoints.map j.hom z, ?_, ?_⟩
  · rw [j.integralPointMap_naturality]
    have hr : (RelativeRoot.subgroup i a).IsRepresentedBy
        (IntegralModel.SplitRoot.genericHom D.neutral hT T.inclusion χ hχ) := by
      rw [← hχa, ← T.generic_rootFunctor_eq χ]
      exact IntegralModel.SplitRoot.isRepresentedBy_genericHom
        D.neutral hT T.inclusion χ hχ
    change rationalPoints.map
      (IntegralModel.SplitRoot.genericHom D.neutral hT T.inclusion χ hχ)
      (M.integralPointMap z) ∈ (RelativeRoot.subgroup i a).carrier _
    rw [← hr.2]
    exact ⟨M.integralPointMap z, rfl⟩
  · rw [j.reduction_naturality, hz]
    change w ≫ j.specialFibreMap.hom.hom ≠ 1
    rw [hw]
    exact hv1

end IntegralTorusData

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance hyperspecialTriple_integerAlgebra :
    Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance hyperspecialTriple_integerScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private def hyperspecialTriple_groupIso {B : Scheme.{u}} {T T' : CommGroupScheme B}
    (e : T ≅ T') : T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg CommGroupScheme.groupHom e.hom_inv_id
  inv_hom_id := congrArg CommGroupScheme.groupHom e.inv_hom_id

/-- **Integral tori from a relative torus.** Let `𝒯` be a relative torus over `𝒪[F]` with a
closed embedding `j` in the neutral model of `D`. Every split closed subtorus `iS` of `G` which
factors through the generic fibre of `j` is the generic fibre of a closed split integral torus
of the neutral model. -/
theorem exists_integralTorusData_of_relativeTorus
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsSplitSubtorus iS) (D : RelativeComponentModelData ↥𝒪[F] F G)
    (𝒯 : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (h𝒯 : RelativeTorus.IsTorus 𝒯.toGrp)
    (j : 𝒯.toGrp ⟶ D.neutral.group) (hj : IsClosedSubgroup j)
    (f : S.toGrp ⟶ ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj 𝒯).toGrp)
    (hf : f ≫ D.neutral.genericTorusMap 𝒯 j = iS) :
    ∃ T : IntegralTorusData D S iS, T.IsClosedSplit := by
  let : HenselianLocalRing ↥𝒪[F] := henselianLocalRing_integer
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Smooth 𝒯.toGrp.X.hom := h𝒯.smooth
  let 𝒩 : IntegralModel ↥𝒪[F] F
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj 𝒯).toGrp :=
    { group := 𝒯.toGrp
      affine := hj.isAffineHom
      flat := inferInstance
      finiteType := inferInstance
      genericIso := Iso.refl _ }
  let φ : 𝒩.Hom D.neutral (D.neutral.genericTorusMap 𝒯 j) :=
    { hom := j
      generic_comm := (Category.id_comp _).symm }
  have hsplit : IsSplitTorus
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).obj 𝒯.toGrp) :=
    (h𝒯.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).isSplitTorus_of_henselian
      (k := IsLocalRing.ResidueField (fixedFieldIntegers F)) IsLocalRing.residue_surjective
  have hv' : ∀ c : inertiaFixedField F, MaximalUnramified.valuation F c ≤ 1 ↔
      c ∈ (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)).range := by
    intro c
    rw [← Valuation.mem_valuationSubring_iff, MaximalUnramified.mem_valuationSubring_iff]
    constructor
    · intro h
      exact ⟨⟨c, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hb : (characterValuationKernel (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) S.toGrp)).map
        (rationalPoints.map
          ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map iS)) ≤
      (D.neutral.baseChange (fixedFieldIntegers F) (inertiaFixedField F)).integralPoints := by
    rintro _ ⟨s, hs, rfl⟩
    have ht := map_characterValuationKernel_le (MaximalUnramified.valuation F)
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map f) ⟨s, hs, rfl⟩
    have h := (φ.baseChangeCoefficients (fixedFieldIntegers F) (inertiaFixedField F)
      ).map_mem_integralPoints
        ((𝒩.baseChange (fixedFieldIntegers F) (inertiaFixedField F)
          ).characterValuationKernel_le_integralPoints_of_isSplitTorus hv' hsplit ht)
    rw [← hf, Functor.map_comp]
    exact h
  have hv (a : (fixedFieldIntegers F)ˣ) :
      MaximalUnramified.valuation F
        (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (a : fixedFieldIntegers F)) =
          1 :=
    (MaximalUnramified.valuation_isEquiv F).eq_one_iff_eq_one.mpr
      ((Langlands.LocalGalois.Separable.isUnit_iff_eq_one (fixedFieldValuation F)
        (a : fixedFieldIntegers F)).mp a.isUnit)
  obtain ⟨𝒮, j', e, h𝒮, hj', hgen⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_baseChange
      D.neutral (fixedFieldIntegers F) (inertiaFixedField F)
      (MaximalUnramified.valuation F) hv
      (fun x hx => (IntegralModel.unramifiedIntegerRange_intersection x).mp hx)
      iS hiS.1 hiS.2 hb
  exact ⟨{ torus := 𝒮
           genericIso := hyperspecialTriple_groupIso e
           inclusion := j'
           generic_comm := hgen }, h𝒮, hj'⟩

/-- **Integral opposite-root triples.** Let `D` be relative-component model data
over `𝒪[F]` whose neutral special fibre is connected reductive, and let `T` be a
closed split integral torus whose generic fibre is a maximal split torus `iS`. Every
relative root `a` of `iS` has a nonidentity integral point `g` of its root group and
an opposite factor pair `(g', g'')` in the root group of `-a` with integral factors,
such that `g' * g * g''` normalizes `iS`. -/
theorem exists_integral_oppositeTriple_of_integralTorus
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    (hiS : IsMaximalSplitTorus iS)
    (D : RelativeComponentModelData ↥𝒪[F] F G)
    (hD : IsConnectedReductive D.neutral.specialFibre)
    (T : IntegralTorusData D S iS) (hT : T.IsClosedSplit)
    {a : characterLattice S} (ha : a ∈ relativeRoots iS) :
    ∃ g ∈ rootGroupPoints iS a, g ≠ 1 ∧ g ∈ D.neutral.integralPoints ∧
      ∃ p : rationalPoints G × rationalPoints G,
        RelativeRoot.IsOppositeFactorPair iS a g p ∧
          p.1 ∈ D.neutral.integralPoints ∧ p.2 ∈ D.neutral.integralPoints := by
  let : HenselianLocalRing ↥𝒪[F] := henselianLocalRing_integer
  let : Mono iS.hom.hom.left := hiS.isSplitSubtorus.mono
  obtain ⟨x, hxa, hx1⟩ := T.exists_integral_rootPoint_reduction_ne_one hT.1 ha
  let g := D.neutral.integralPointMap x
  have hg1 : g ≠ 1 := by
    intro h
    apply hx1
    have hx : x = 1 := D.neutral.integralPointMap_injective (by rw [map_one]; exact h)
    rw [hx, map_one]
  have hgR : g ∈ D.neutral.integralPoints := ⟨x, rfl⟩
  have hpos : g ∉ (SpecialFibreQuotientData.identityQuotient D).positivePoints := by
    intro h
    obtain ⟨x', hx', hxx'⟩ :=
      (SpecialFibreQuotientData.mem_identityQuotient_positivePoints D g).mp h
    have hx : x' = x := D.neutral.integralPointMap_injective hxx'
    rw [hx] at hx'
    exact hx1 hx'
  obtain ⟨p, hp⟩ := ((rootRankOneFactorization F G hG S iS hiS) a ha g hxa hg1).1.exists
  have hQ := SpecialFibreQuotientData.identityQuotient_isReductiveQuotient D hD
  have hint := (integralOppositeFactors F G hG S iS hiS D T
    (SpecialFibreQuotientData.identityQuotient D) hT hQ a ha g hxa hg1 hgR
    p.1 hp.1 p.2 hp.2.1 hp.2.2).mpr hpos
  exact ⟨g, hxa, hg1, hgR, p, hp, hint⟩

end LocalField

end Langlands.BruhatTits.IntegralModels
