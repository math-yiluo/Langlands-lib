import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionCharts
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionParameters
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylCoordinates
import Langlands.Representation.Plancherel.ActualConjugateLeviTransportEval
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetEval

/-! # Target compact charts of actual semistandard Weyl fiber comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.Plancherel.ActualConjugateLeviCoherence

open DynamicOppositeStandardIntertwining

section InverseChart

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))

/-- Untwisted values of the inverse compact tensor chart are the compact
values. -/
theorem fiberEval_compactTensorEquiv_symm (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (hψK : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (z : unramifiedCharacters (normCharacters χ))
    (w : ActualCommonLeviCompactTensor.compactFiber χ K ψ hψ A) (k : K.prod K) :
    fiberEval χ ψ hψ A z ((ActualCommonLeviCompactTensor.compactTensorEquiv χ hG K hK ψ hψ hψK A z).symm w)
        (k : RationalPoint F G.X × RationalPoint F G.X) =
      (untwistValue χ A z).symm (compactEval hG K hK χ ψ hψ hψK A w k) := by
  have b := compactEval_compactTensorEquiv hG K hK χ ψ hψ hψK A z
    ((ActualCommonLeviCompactTensor.compactTensorEquiv χ hG K hK ψ hψ hψK A z).symm w) k
  rw [LinearEquiv.apply_symm_apply] at b
  exact ((untwistValue χ A z).eq_symm_apply).mpr b.symm

end InverseChart

end Langlands.Plancherel.ActualConjugateLeviCoherence

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

section Target

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)

set_option hygiene false in
local notation "H" => rationalPoints G
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "pUg" => ActualCommonLeviV3.unitaryParameter χg
set_option hygiene false in
local notation "pTg" => DynamicOppositeStandardIntertwining.parameterTransport χg
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "eT" => m.unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π eT z
set_option hygiene false in
local notation "h₀" => reverseLeviMembership r
set_option hygiene false in
local notation "f₁" => (leviConjugation χ g).symm
set_option hygiene false in
local notation "hc" => conjugateAnchor_eq hP d.compact n χ r.levi_eq
set_option hygiene false in
local notation "h₂" => CoefficientFiber.leviMembership χg hc
set_option hygiene false in
local notation "evIq" A:max => Induction.eval ((parabolic q).prod (parabolic q))
  (inducingRepresentation ((decomposition q).prod (decomposition q))
    ((isClosed_radical q).prod (isClosed_radical q)) (productLeviObject (A) (A).contragredient))
set_option hygiene false in
local notation "libB" z:max => (conjugationFunctor g (WeylOrbits.conjugationMembership hP K n)).obj
  (Az z).val.obj
set_option hygiene false in
local notation "Tw1g" z:max => ActualCommonLeviTensor.twistObject χg (pUg (zg 1))
  (conjugateRepresentation χ g (B (Az z)))

theorem leviConjugation_symm_coe (y : DynamicOppositeStandardIntertwining.levi χg) :
    (((f₁) y : DynamicOppositeStandardIntertwining.levi χ) : H) = g⁻¹ * (y : H) * g := by
  have h := leviConjugation_apply_coe χ g ((f₁) y)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  change ((f₁) y : H) = g⁻¹ * (y : H) * g
  rw [h]
  group

omit [LocallyOfFiniteType G.X.hom] in
theorem parameterTransport_conjugate_one_apply
    (x : DynamicOppositeStandardIntertwining.levi χg) :
    (pTg (pUg (zg 1))).val x = 1 := by
  rw [map_one, map_one, map_one]
  rfl

/-- The explicit identity of carriers from the intrinsic reading of the
dynamic target object at the conjugate unit parameter to the conjugate
representative. -/
def targetBackEquiv (z : Fin (rationalImageRank m.scheme) → Circle) :
    (CoefficientFiber.intrinsicInducing χg hc (Tw1g z)).representation.Equiv
      ((conjugationFunctor g (WeylOrbits.conjugationMembership hP K n)).obj
        (Az z).val.obj).representation :=
  pullbackTwistThreeEquiv (conjugationEquiv 1 (h₀)) (f₁) (conjugationEquiv 1 (h₂))
    (conjugationEquiv g (WeylOrbits.conjugationMembership hP K n)) (Az z).val.obj (pTg (pUg (zg 1))).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _)
    (fun x => by
      apply Subtype.ext
      change (1 : H)⁻¹ * (((f₁) (conjugationEquiv 1 (h₂) x) : DynamicOppositeStandardIntertwining.levi χ) : H) * 1 =
        g⁻¹ * (x : H) * g
      rw [leviConjugation_symm_coe]
      change (1 : H)⁻¹ * (g⁻¹ * ((1 : H)⁻¹ * (x : H) * 1) * g) * 1 = g⁻¹ * (x : H) * g
      simp only [inv_one, one_mul, mul_one])
    (fun x => parameterTransport_conjugate_one_apply d hP n r _)

set_option backward.isDefEq.respectTransparency.types false in
/-- The target fiber identification with the explicit carrier identity. -/
def targetFiberEquiv' (z : Fin (rationalImageRank m.scheme) → Circle) :=
  (CoefficientFiber.fiberEquiv r' d' χg hc (Tw1g z)).trans
    (productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
      (targetBackEquiv m d hP n π r z))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two target fiber identifications agree, since the conjugate
representative is irreducible and admissible. -/
theorem targetFiberEquiv_eq (z : Fin (rationalImageRank m.scheme) → Circle) :
    targetFiberEquiv r r' d d' hP n (Az z).val.obj = targetFiberEquiv' m d d' hP n π r r' z := by
  have hB : ((conjugationFunctor g (WeylOrbits.conjugationMembership hP K n)).obj
      (Az z).val.obj).IsAdmissible := (conjugateBase hP K n (Az z).val).property.2
  have hi : ((conjugationFunctor g (WeylOrbits.conjugationMembership hP K n)).obj
      (Az z).val.obj).representation.IsIrreducible := (conjugateBase hP K n (Az z).val).property.1
  unfold targetFiberEquiv targetFiberEquiv'
  dsimp only
  refine DFunLike.ext _ _ (fun Y => ?_)
  with_reducible_and_instances
    exact trans_transport_apply_eq (decomposition q) (isClosed_radical q) hB hi
      _ _ (targetBackEquiv m d hP n π r z) Y

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Target values of the explicit fiber identification are the identity
conjugates of the dynamic values, read through the explicit carrier identity. -/
theorem targetValue (z : Fin (rationalImageRank m.scheme) → Circle)
    (Y : ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (Az z))) K P₁ (zg 1))
    (x : H × H) :
    (evIq (libB z)) (targetFiberEquiv' m d d' hP n π r r' z Y) x =
      productCoefficientLeviEquiv (targetBackEquiv m d hP n π r z)
        (conjugateValue 1 (h₂) (Tw1g z)
          (Induction.eval ((DynamicOppositeStandardIntertwining.parabolic r'.hom).prod
              (DynamicOppositeStandardIntertwining.parabolic r'.hom))
            (leviInflatedInducingRepresentation
              ((DynamicCommonLeviComposition.commonDecomposition χg r'.hom
                (r'.levi_eq.trans (hc).symm)).prod
                (DynamicCommonLeviComposition.commonDecomposition χg r'.hom
                  (r'.levi_eq.trans (hc).symm)))
              ((DynamicOppositeStandardIntertwining.radical_isClosed r'.hom).prod
                (DynamicOppositeStandardIntertwining.radical_isClosed r'.hom))
              (productLeviObject (Tw1g z) (Tw1g z).contragredient)) Y x)) := by
  have e4 := CoefficientFiber.fiberEquiv_eval r' d' χg hc (Tw1g z) Y x
  have e4' : (evIq (CoefficientFiber.intrinsicInducing χg hc (Tw1g z)))
      (CoefficientFiber.fiberEquiv r' d' χg hc (Tw1g z) Y :
        productInducedCoefficientObject (decomposition q) (isClosed_radical q)
          (CoefficientFiber.intrinsicInducing χg hc (Tw1g z))) x =
      conjugateValue 1 (h₂) (Tw1g z)
        (Induction.eval ((DynamicOppositeStandardIntertwining.parabolic r'.hom).prod
            (DynamicOppositeStandardIntertwining.parabolic r'.hom))
          (leviInflatedInducingRepresentation
            ((DynamicCommonLeviComposition.commonDecomposition χg r'.hom
              (r'.levi_eq.trans (hc).symm)).prod
              (DynamicCommonLeviComposition.commonDecomposition χg r'.hom
                (r'.levi_eq.trans (hc).symm)))
            ((DynamicOppositeStandardIntertwining.radical_isClosed r'.hom).prod
              (DynamicOppositeStandardIntertwining.radical_isClosed r'.hom))
            (productLeviObject (Tw1g z) (Tw1g z).contragredient)) Y x) := by
    with_reducible_and_instances exact e4
  have e6 : (evIq (libB z)) (targetFiberEquiv' m d d' hP n π r r' z Y) x =
      productCoefficientLeviEquiv (targetBackEquiv m d hP n π r z)
        ((evIq (CoefficientFiber.intrinsicInducing χg hc (Tw1g z)))
          (CoefficientFiber.fiberEquiv r' d' χg hc (Tw1g z) Y :
            productInducedCoefficientObject (decomposition q) (isClosed_radical q)
              (CoefficientFiber.intrinsicInducing χg hc (Tw1g z))) x) := by
    have e6a : (targetFiberEquiv' m d d' hP n π r r' z) Y =
        productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
          (targetBackEquiv m d hP n π r z)
          (CoefficientFiber.fiberEquiv r' d' χg hc (Tw1g z) Y :
            productInducedCoefficientObject (decomposition q) (isClosed_radical q)
              (CoefficientFiber.intrinsicInducing χg hc (Tw1g z))) := by
      unfold targetFiberEquiv'
      with_reducible_and_instances exact Representation.Equiv.trans_apply _ _ _
    have e6b := productInducedCoefficientTransport_eval (decomposition q) (isClosed_radical q)
      (targetBackEquiv m d hP n π r z) (CoefficientFiber.fiberEquiv r' d' χg hc (Tw1g z) Y :
        productInducedCoefficientObject (decomposition q) (isClosed_radical q)
          (CoefficientFiber.intrinsicInducing χg hc (Tw1g z))) x
    exact (congrArg (fun F : productInducedCoefficientObject (decomposition q) (isClosed_radical q)
      (libB z) => (evIq (libB z)) F x) e6a).trans e6b
  exact e6.trans (congrArg (productCoefficientLeviEquiv (targetBackEquiv m d hP n π r z)) e4')

/-! ### The target chart -/

set_option hygiene false in
local notation "A₀" => baseRepresentative m π
set_option hygiene false in
local notation "c" z:max => dynamicParameter m r z
set_option hygiene false in
local notation "Tz" z:max s:max => targetTwistEquiv m d hP n π r z s
set_option hygiene false in
local notation "TrT" z:max s:max =>
  representativeTransport χg hG K P₁ (zg (s * c z)) (zg s) (Tz z s)
set_option hygiene false in
local notation "ucT" s:max =>
  unitaryChart χg hG (conjugateRepresentation χ g (B (A₀))) K d.isCompact P₁ (zg s)
set_option hygiene false in
local notation "zs" z:max => (conjugateUnitaryCoordinates m m' hP K n).symm z
set_option hygiene false in
local notation "pCR'" z:max => parameterCompactRestriction (π := conjugateBase hP K n π)
  (decomposition q) (isClosed_radical q) m'.unitaryCoordinates.toMulEquiv d'.compact
  (isClosed_parabolic q) d'.isCompact m'.continuous_normCharacters d'.projection_continuous
  d'.factorization z

/-- The target character at a target coordinate is the source character at the
conjugate coordinate, read through the inverse conjugation of Levi points. -/
theorem conjugateCoordinate_character (z : Fin (rationalImageRank m'.scheme) → Circle)
    (x : levi q) :
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z).val x =
      (unitaryTorusParameter m.normCharacters eT (zs z)).val (leviPullback hP K n x) := by
  have h := conjugateCharacterEquiv_eval m m' hP K n (m.unitaryCoordinates.symm (zs z)) x
  have hc' : conjugateCharacterEquiv hP K n m m' (m.unitaryCoordinates.symm (zs z)) =
      m'.unitaryCoordinates.symm z := by
    simp [conjugateUnitaryCoordinates]
  rw [hc'] at h
  exact h

/-- The identity of carriers between the conjugate of the source
representative at the conjugate coordinate and the target representative. -/
def targetParameterEquiv (z : Fin (rationalImageRank m'.scheme) → Circle) :
    (conjugateRepresentative hP K n m m' π (Az (zs z))).val.obj.representation.Equiv
      (unitaryOrbitParameterRepresentative m'.normCharacters (conjugateBase hP K n π)
        m'.unitaryCoordinates.toMulEquiv z).val.obj.representation :=
  ActualConjugateLeviTwist.pullbackTwistEquiv (leviPullback hP K n) π.obj _ _
    (unramifiedCharacter_isOpen_ker _ _) (unramifiedCharacter_isOpen_ker _ _)
    (fun x => congrArg (fun u : ℂˣ => u) (conjugateCoordinate_character m m' d hP n z x))

/-- The dynamic part of the target chart: inverse compact chart of the
conjugated base object at the shifted parameter, followed by the twist
transport of the conjugated objects. -/
def targetDynamicPart (z : Fin (rationalImageRank m.scheme) → Circle) :
    ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
        (conjugateRepresentation χ g (B (A₀))) →ₗ[ℂ]
      ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (Az z))) K P₁ (zg 1) :=
  ((TrT z 1)).toLinearMap ∘ₗ (ucT (1 * c z)).symm.toLinearMap

theorem targetDynamicPart_apply (z : Fin (rationalImageRank m.scheme) → Circle)
    (w : ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
      (conjugateRepresentation χ g (B (A₀)))) :
    targetDynamicPart m d d' hP n π r r' hK z w = (TrT z 1) ((ucT (1 * c z)).symm w) := by
  simp only [targetDynamicPart, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Representation.Equiv.coe_toLinearMap]

set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic part of the target chart at a target torus coordinate. -/
def targetStaticPart (z : Fin (rationalImageRank m'.scheme) → Circle) :
    ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (Az (zs z)))) K P₁ (zg 1)
      →ₗ[ℂ] ProductInducedCompactPicture (decomposition q) d'.compact (conjugateBase hP K n π).obj :=
  (pCR' z).toLinearMap ∘ₗ
    (productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
      (targetParameterEquiv m m' d hP n π z)).toLinearMap ∘ₗ
    (targetFiberEquiv' m d d' hP n π r r' (zs z)).toLinearMap

/-- The target chart at a target torus coordinate. -/
def targetChart (z : Fin (rationalImageRank m'.scheme) → Circle) :
    ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
        (conjugateRepresentation χ g (B (A₀))) →ₗ[ℂ]
      ProductInducedCompactPicture (decomposition q) d'.compact (conjugateBase hP K n π).obj :=
  targetStaticPart m m' d d' hP n π r r' hK z ∘ₗ targetDynamicPart m d d' hP n π r r' hK (zs z)

set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor value map of the target chart at a target torus coordinate. -/
def targetTensorMap (z : Fin (rationalImageRank m'.scheme) → Circle) :
    CoefficientTensor (conjugateRepresentation χ g (B (A₀))) →ₗ[ℂ]
      CoefficientTensor (conjugateBase hP K n π).obj :=
  (productCompactTwistTensorEquiv m'.normCharacters
      (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
      (conjugateBase hP K n π).obj).toLinearMap ∘ₗ
    (productCoefficientLeviEquiv (targetParameterEquiv m m' d hP n π z)).toLinearMap ∘ₗ
    (productCoefficientLeviEquiv (targetBackEquiv m d hP n π r (zs z))).toLinearMap ∘ₗ
    (conjugateValue 1 (h₂) (Tw1g (zs z))).toLinearMap ∘ₗ
    (productCoefficientLeviEquiv (Tz (zs z) 1)).toLinearMap ∘ₗ
    (productCompactTwistTensorEquiv (DynamicOppositeStandardIntertwining.leviNormCharacters χg)
      (pTg (pUg (zg (1 * c (zs z))))) (conjugateRepresentation χ g (B (A₀)))).symm.toLinearMap

theorem targetConjugation_comp (x : levi q) :
    conjugationEquiv 1 (h₀) ((f₁) (conjugationEquiv 1 (h₂) x)) =
      conjugationEquiv g (WeylOrbits.conjugationMembership hP K n) x := by
  apply Subtype.ext
  change (1 : H)⁻¹ * (((f₁) (conjugationEquiv 1 (h₂) x) : DynamicOppositeStandardIntertwining.levi χ) : H) * 1 =
    g⁻¹ * (x : H) * g
  rw [leviConjugation_symm_coe]
  change (1 : H)⁻¹ * (g⁻¹ * ((1 : H)⁻¹ * (x : H) * 1) * g) * 1 = g⁻¹ * (x : H) * g
  simp only [inv_one, one_mul, mul_one]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor value map of the target chart is the identity conjugation of
values followed by the identity of carriers; it does not depend on the target
torus coordinate. -/
theorem targetTensorMap_apply (z : Fin (rationalImageRank m'.scheme) → Circle)
    (t : CoefficientTensor (conjugateRepresentation χ g (B (A₀)))) :
    targetTensorMap m m' d hP n π r z t =
      productCoefficientLeviEquiv (pullbackThreeEquiv (conjugationEquiv 1 (h₀)) (f₁)
          (conjugationEquiv 1 (h₂)) (conjugationEquiv g (WeylOrbits.conjugationMembership hP K n))
          π.obj (targetConjugation_comp d hP n r))
        (conjugateValue 1 (h₂) _ t) := by
  have hb : ∀ x : DynamicOppositeStandardIntertwining.levi χg,
      (pTg (pUg (zg 1))).val x *
          (unitaryTorusParameter m.normCharacters eT (zs z)).val
            (conjugationEquiv 1 (h₀) ((f₁) x)) =
        (pTg (pUg (zg (1 * c (zs z))))).val x := by
    intro x
    have h1 := ActualParabolicUnitaryTranslation.unitaryParameter_conjugation_apply χ g 1 x
    have h2 := ActualParabolicUnitaryTranslation.unitaryParameter_conjugation_apply χ g
      (1 * c (zs z)) x
    have h3 := dynamicParameter_mul_apply m r (zs z) 1 ((f₁) x)
    rw [h1, h2]
    exact h3
  have hv : ∀ x : levi q,
      (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z).val x =
        (unitaryTorusParameter m.normCharacters eT (zs z)).val
          (conjugationEquiv g (WeylOrbits.conjugationMembership hP K n) x) :=
    fun x => conjugateCoordinate_character m m' d hP n z x
  have key := targetTensorChain_eq m.normCharacters
    (DynamicOppositeStandardIntertwining.leviNormCharacters χg) m'.normCharacters
    (conjugationEquiv 1 (h₀)) (f₁) (h₂)
    (conjugationEquiv g (WeylOrbits.conjugationMembership hP K n))
    (targetConjugation_comp d hP n r) π.obj
    (unitaryTorusParameter m.normCharacters eT (zs z)) (pTg (pUg (zg 1)))
    (pTg (pUg (zg (1 * c (zs z)))))
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
    hb (fun x => parameterTransport_conjugate_one_apply d hP n r _) hv t
  simp only [targetTensorMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact key

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Values of the inverse compact chart of the conjugated base object. -/
theorem targetInverseChart_eval (z : Fin (rationalImageRank m.scheme) → Circle)
    (w : ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
      (conjugateRepresentation χ g (B (A₀))))
    (k : d'.compact.prod d'.compact) :
    fiberEval χg (P₁).cocharacter (P₁).centralizer_eq (conjugateRepresentation χ g (B (A₀)))
        (pUg (zg (1 * c z))) ((ucT (1 * c z)).symm w) (k : H × H) =
      (untwistValue χg (conjugateRepresentation χ g (B (A₀))) (pUg (zg (1 * c z)))).symm
        (compactEval hG K d.isCompact χg (P₁).cocharacter (P₁).centralizer_eq (P₁).iwasawa
          (conjugateRepresentation χ g (B (A₀))) w ⟨(k : H × H), by
            rw [← hK]
            exact k.2⟩) :=
  fiberEval_compactTensorEquiv_symm hG K d.isCompact χg (P₁).cocharacter
    (P₁).centralizer_eq (P₁).iwasawa (conjugateRepresentation χ g (B (A₀)))
    (pUg (zg (1 * c z))) w ⟨(k : H × H), by
      rw [← hK]
      exact k.2⟩

/-- Values of the dynamic part of the target chart. -/
theorem targetDynamic_eval (z : Fin (rationalImageRank m.scheme) → Circle)
    (w : ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
      (conjugateRepresentation χ g (B (A₀))))
    (k : d'.compact.prod d'.compact) :
    fiberEval χg (P₁).cocharacter (P₁).centralizer_eq (conjugateRepresentation χ g (B (Az z)))
        (pUg (zg 1)) ((TrT z 1) ((ucT (1 * c z)).symm w)) (k : H × H) =
      productCoefficientLeviEquiv (Tz z 1)
        ((untwistValue χg (conjugateRepresentation χ g (B (A₀))) (pUg (zg (1 * c z)))).symm
          (compactEval hG K d.isCompact χg (P₁).cocharacter (P₁).centralizer_eq (P₁).iwasawa
            (conjugateRepresentation χ g (B (A₀))) w ⟨(k : H × H), by
              rw [← hK]
              exact k.2⟩)) :=
  (targetTransport_eval m d d' hP n π r r' hK z 1 _ _).trans
    (congrArg (productCoefficientLeviEquiv (Tz z 1))
      (targetInverseChart_eval m d d' hP n π r r' hK z w k))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compact values of the target chart are the values of the target tensor map
at the dynamic compact values. -/
theorem targetChart_eval (z : Fin (rationalImageRank m'.scheme) → Circle)
    (w : ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq
      (conjugateRepresentation χ g (B (A₀))))
    (k : d'.compact.prod d'.compact) :
    Induction.eval _ _ (targetChart m m' d d' hP n π r r' hK z w) k =
      targetTensorMap m m' d hP n π r z
        (compactEval hG K d.isCompact χg (P₁).cocharacter (P₁).centralizer_eq (P₁).iwasawa
          (conjugateRepresentation χ g (B (A₀))) w ⟨(k : H × H), by
            rw [← hK]
            exact k.2⟩) := by
  simp only [targetChart, targetStaticPart, LinearMap.comp_apply]
  refine (productInducedCompactEquiv_eval m'.normCharacters (decomposition q) d'.compact
    (isClosed_parabolic q) d'.isCompact m'.continuous_normCharacters d'.projection_continuous
    (isClosed_radical q) d'.factorization
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
    (conjugateBase hP K n π).obj _ k).trans ?_
  refine (congrArg (productCompactTwistTensorEquiv m'.normCharacters
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
    (conjugateBase hP K n π).obj)
    (productInducedCoefficientTransport_eval (decomposition q) (isClosed_radical q) _ _ _)).trans ?_
  refine (congrArg (fun u => productCompactTwistTensorEquiv m'.normCharacters
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
    (conjugateBase hP K n π).obj
    (productCoefficientLeviEquiv (targetParameterEquiv m m' d hP n π z) u))
    (targetValue m d d' hP n π r r' hK (zs z) _ _)).trans ?_
  simp only [targetTensorMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine congrArg (fun u => productCompactTwistTensorEquiv m'.normCharacters
    (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z)
    (conjugateBase hP K n π).obj
    (productCoefficientLeviEquiv (targetParameterEquiv m m' d hP n π z)
      (productCoefficientLeviEquiv (targetBackEquiv m d hP n π r (zs z))
        (conjugateValue 1 (h₂) (Tw1g (zs z)) u)))) ?_
  refine Eq.trans (b := fiberEval χg (P₁).cocharacter (P₁).centralizer_eq
    (conjugateRepresentation χ g (B (Az (zs z)))) (pUg (zg 1))
    (targetDynamicPart m d d' hP n π r r' hK (zs z) w) (k : H × H)) rfl ?_
  refine (congrArg (fun Y => fiberEval χg (P₁).cocharacter (P₁).centralizer_eq
    (conjugateRepresentation χ g (B (Az (zs z)))) (pUg (zg 1)) Y (k : H × H))
    (targetDynamicPart_apply m d d' hP n π r r' hK (zs z) w)).trans ?_
  exact targetDynamic_eval m d d' hP n π r r' hK (zs z) w k

/-- The target chart does not depend on the target torus coordinate. -/
theorem targetChart_eq (z z' : Fin (rationalImageRank m'.scheme) → Circle) :
    targetChart m m' d d' hP n π r r' hK z = targetChart m m' d d' hP n π r r' hK z' := by
  apply LinearMap.ext
  intro w
  apply TranslatedCoefficientValue.smoothFunctions_ext
  intro k
  exact (targetChart_eval m m' d d' hP n π r r' hK z w k).trans
    ((targetTensorMap_apply m m' d hP n π r z _).trans
      ((targetTensorMap_apply m m' d hP n π r z' _).symm.trans
        (targetChart_eval m m' d d' hP n π r r' hK z' w k).symm))

end Target

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
