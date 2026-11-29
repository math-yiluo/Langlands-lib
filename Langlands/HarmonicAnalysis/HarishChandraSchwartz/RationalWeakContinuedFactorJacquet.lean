import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakFactorJacquetDescent
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorCompact
import Langlands.Representation.Plancherel.ActualCommonLeviTensor

/-! # Jacquet descent of a continued weak-expansion factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "j" => Standard.leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hj" => outer_isRepresentedBy (i := i) (ν := ν) I' α hα
set_option hygiene false in
local notation "hc" => Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hR" => auxiliary_realization hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I))
  (isClosed_standardUnipotentPoints i ν (rootSet i ν I))

set_option hygiene false in
local notation "d₀" => commonDecomposition ψ θs hθψ
set_option hygiene false in
local notation "d₁" => commonDecomposition ψ ψ rfl
set_option hygiene false in
local notation "u₀" => radical_isClosed θs
set_option hygiene false in
local notation "u₁" => radical_isClosed ψ
set_option hygiene false in
local notation "Bconj(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "SLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₀ u₀).obj (Bconj(B))
set_option hygiene false in
local notation "TLevi(" B ")" => (DynamicNormalization.leviTwistedInductionFunctor d₁ u₁).obj (Bconj(B))
set_option hygiene false in
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv (decomposition χs) (radical_isClosed χs)
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)

section Descent

variable (B : SmoothRep.{0, u, uV} ℂ M₁)
  (J : (SLevi(B)).representation.IntertwiningMap (TLevi(B)).representation)

set_option maxHeartbeats 1800000 in
/-- Translate, apply the auxiliary intertwiner, and induce in stages through the outer parabolic. -/
def cFactorStagedIntertwinerOfMap :=
  let translation := factorTranslation hG hi hν I I' hζ n hn α hα B
  let inputNorm := normalizedInductionLeviEquiv d₀ u₀ (radical_unimodular θs hG) (Bconj(B))
  let outputNorm := normalizedInductionLeviEquiv d₁ u₁ (radical_unimodular ψ hG) (Bconj(B))
  let stages := SmoothRep.hom ((RealizedLeviStages.inductionInStagesIso F hG θ j hj hc χs ψ hR
    u₁ (radical_isClosed θ) (levi_isClosed θ)).app (Bconj(B))).hom
  stages.comp (outputNorm.symm.toIntertwiningMap.comp
    (J.comp (inputNorm.toIntertwiningMap.comp translation.toIntertwiningMap)))

set_option maxHeartbeats 1800000 in
/-- Descent of an auxiliary intertwiner by normalized first adjointness. -/
def cFactorJacquetHomOfMap :=
  FirstAdjointness.forward (decomposition θ) (radical_isClosed θ)
    (radical_unimodular θ hG) _ _
    (cFactorStagedIntertwinerOfMap hG hi hν I I' hζ n hn α hα B J)

set_option maxHeartbeats 1800000 in
/-- The map on vectors obtained by translation, the auxiliary intertwiner, and restriction. -/
def cFactorOfMap :=
  let translation := factorTranslation hG hi hν I I' hζ n hn α hα B
  let inputNorm := normalizedInductionLeviEquiv d₀ u₀ (radical_unimodular θs hG) (Bconj(B))
  let outputNorm := normalizedInductionLeviEquiv d₁ u₁ (radical_unimodular ψ hG) (Bconj(B))
  let restrict := factorRestriction hG hi hν I I' hζ n hn α hα (Bconj(B))
  (StageChange(B)).toLinearMap ∘ₗ restrict ∘ₗ outputNorm.symm.toLinearMap ∘ₗ
    J.toLinearMap ∘ₗ inputNorm.toLinearMap ∘ₗ translation.toLinearMap

set_option maxHeartbeats 3000000 in
/-- Evaluating the descended map on a class recovers restriction of the intertwiner. -/
theorem cFactorJacquetHomOfMap_mk (v : (Source).obj B) :
    (StageChange(B)) (cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J
      (Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v)) =
      cFactorOfMap hG hi hν I I' hζ n hn α hα B J v := by
  rfl

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hCST : CentralSplitTorusCharacterStatement.{u})

set_option maxHeartbeats 3000000 in
/-- At convergence the construction specializes to the defining V.1 factor. -/
theorem cFactorOfMap_integral
    (hB : FactorConverges hG hi hν I I' hζ n hn α hα K hK (Bconj(B))) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B
        (factorIntertwiner hG hi hν I I' hζ n hn α hα K hK hCST (Bconj(B)) hB) =
      cFactor hG hi hν I I' hζ n hn α hα K hK hCST B hB := by
  rfl

end Descent

section Continuation

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (B : SmoothRep.{0, u, uV} ℂ M₁)

set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "X" => unramifiedCharacters (fun a => (rationalNormCharacters M₀ a).toMul)
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I)
  (fun a => (rationalNormCharacters M₀ a).toMul)
set_option hygiene false in
local notation "par" => rationalUnramifiedParameterHomeomorph
  (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "Bz(" z ")" => B.twist (Φ z).val.toMonoidHom
  (unramifiedCharacter_isOpen_ker (leviRationalNormCharacters i ν I) (Φ z))
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ)

variable (p : ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)))
  (z : X) (hz : par z ∈ p.regularRegion)

set_option maxHeartbeats 5000000 in
/-- Transport the continued standard integral back to the conjugate of the actual upper twist. -/
def cFactorContinuedIntertwiner :
    (SLevi(Bz(z))).representation.IntertwiningMap (TLevi(Bz(z))).representation :=
  let e := factorConjugateTwistEquiv hG hi hν I I' hζ n hn α hα B z
  let e₀ := CoefficientConjugation.leviInductionCongr d₀ u₀ (radical_unimodular θs hG) e
  let e₁ := CoefficientConjugation.leviInductionCongr d₁ u₁ (radical_unimodular ψ hG) e
  let J := ContinuedPair.operator ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)) p ⟨par z, hz⟩
  e₁.symm.toIntertwiningMap.comp (J.comp e₀.toIntertwiningMap)

set_option maxHeartbeats 2400000 in
/-- The continued factor as an intertwiner on the actual normalized outer Jacquet module. -/
def cFactorContinuedJacquetHom :=
  cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα (Bz(z))
    (cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz)

end Continuation

end Langlands.HarishChandraSchwartz.WeakExpansion
