import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorJacquet

/-! # Compact evaluation of a continued weak-expansion factor -/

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

private theorem leviInductionCongr_toLinearEquiv
    {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {P M U : Subgroup H} (d : IsSemidirectDecomposition P M U)
    (hU : IsClosed (U : Set H)) (hδ : IsUnimodularModulus U hU)
    {A B : SmoothRep.{0, u, uV} ℂ M} (e : A.representation.Equiv B.representation) :
    (CoefficientConjugation.leviInductionCongr d hU hδ e).toLinearEquiv =
      StandardIntertwining.inducedLeviLinearEquiv d hU e := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rfl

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
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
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
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv (decomposition χs) (radical_isClosed χs)
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)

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

section Compact

open StandardIntertwining

variable (K' : OpenSubgroup (rationalPoints (lowerAmbient i ν (rootSet i ν I'))))
  (hK' : IsCompact (K' : Set (rationalPoints (lowerAmbient i ν (rootSet i ν I')))))
  (hPK' : ∀ g : rationalPoints (lowerAmbient i ν (rootSet i ν I')),
    ∃ q : parabolic χs, ∃ k : K', g = (q : _) * (k : _))

set_option hygiene false in
local notation "Lc" =>
  cFactorCompactTranslation hG hi hν I I' hζ n hn α hα K hK hPK B
set_option hygiene false in
local notation "Rc" =>
  cFactorCompactRestriction hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
set_option hygiene false in
local notation "operator" =>
  ContinuedPair.operator ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)) p ⟨par z, hz⟩
set_option hygiene false in
local notation "continued" =>
  cFactorContinuedIntertwiner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz

set_option maxHeartbeats 2400000 in
/-- The continued c-factor on the fixed compact pictures. -/
def cFactorContinuedOnCompact :=
  Rc z ∘ₗ p.presentation.continuedOperator ⟨par z, hz⟩ ∘ₗ Lc z

set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "κM" => unramifiedNormalizedInductionCompactEquiv dM K
  (isClosed_standardUnipotentPoints i ν (rootSet i ν I))
  (isClosed_standardParabolicPoints_rootSet hG hi hν I) hK
  (factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK))
  νM (continuous_leviRationalNormCharacters i ν I)
  (continuous_projection_standard hG hi hν (rootSet_subset i ν I) dM) (Φ z) B
set_option hygiene false in
local notation "Bₛ" => SmoothRep.pullback
  (lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
    (rootSet_subset i ν I) ζ hζ n hn).symm B
set_option hygiene false in
local notation "κₛ" => unramifiedNormalizedInductionCompactEquiv (decomposition χs) K'
  (radical_isClosed χs) (parabolic_isClosed χs) hK' hPK' (leviNormCharacters χs)
  (DynamicInducedOrbit.leviNormCharacters_continuous χs) (projection_continuous χs)
  (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn (Φ z)) (Bₛ)
set_option hygiene false in
local notation "lowerEq" => normalizedInductionEquivOfEquiv (decomposition χs) (radical_isClosed χs)
  (twistPullbackEquiv hG hi hν I I' hζ n hn B (Φ z))

set_option hygiene false in
local notation "e" => factorConjugateTwistEquiv hG hi hν I I' hζ n hn α hα B z
set_option hygiene false in
local notation "e₀" => inducedLeviLinearEquiv d₀ u₀ e
set_option hygiene false in
local notation "e₁" => inducedLeviLinearEquiv d₁ u₁ e
set_option hygiene false in
local notation "k₀" => compactEquiv ψ hG K hK θs hθψ f₀ (par z) (Bconj(B))
set_option hygiene false in
local notation "k₁" => compactEquiv ψ hG K hK ψ rfl f₁ (par z) (Bconj(B))
set_option hygiene false in
local notation "η₀" => normalizedInductionLeviEquiv d₀ u₀ (radical_unimodular θs hG) (Bconj(Bz(z)))
set_option hygiene false in
local notation "η₁" => normalizedInductionLeviEquiv d₁ u₁ (radical_unimodular ψ hG) (Bconj(Bz(z)))
set_option hygiene false in
local notation "translate" => factorTranslation hG hi hν I I' hζ n hn α hα (Bz(z))
set_option hygiene false in
local notation "restrict" => factorRestriction hG hi hν I I' hζ n hn α hα (Bconj(Bz(z)))
set_option hygiene false in
local notation "a" => (η₀).toLinearMap ∘ₗ (translate).toLinearMap ∘ₗ (κM).symm.toLinearMap
set_option hygiene false in
local notation "b" => (κₛ).toLinearMap ∘ₗ (lowerEq).toLinearMap ∘ₗ (StageChange(Bz(z))).toLinearMap ∘ₗ
    restrict ∘ₗ (η₁).symm.toLinearMap
set_option hygiene false in
local notation "P" => p.presentation.continuedOperator ⟨par z, hz⟩
set_option hygiene false in
local notation "Fcont" => cFactorOfMap hG hi hν I I' hζ n hn α hα (Bz(z)) continued
set_option hygiene false in
local notation "E₀" => CoefficientConjugation.leviInductionCongr d₀ u₀ (radical_unimodular θs hG) e
set_option hygiene false in
local notation "E₁" => CoefficientConjugation.leviInductionCongr d₁ u₁ (radical_unimodular ψ hG) e

set_option maxHeartbeats 300000 in
private theorem continuedMap_eq :
    continued = (E₁).symm.toIntertwiningMap.comp ((operator).comp (E₀).toIntertwiningMap) := rfl

set_option maxHeartbeats 300000 in
private theorem continuedMap_comp_inner (f : SLevi(Bz(z))) :
    ((operator).comp (E₀).toIntertwiningMap) f = operator (E₀ f) := rfl

set_option maxHeartbeats 300000 in
private theorem continuedMap_comp_outer (f : SLevi(Bz(z))) :
    ((E₁).symm.toIntertwiningMap.comp ((operator).comp (E₀).toIntertwiningMap)) f =
      (E₁).symm (((operator).comp (E₀).toIntertwiningMap) f) := rfl

set_option maxHeartbeats 700000 in
private theorem continuedMap_apply_raw (f : SLevi(Bz(z))) :
    continued f = (E₁).symm (operator (E₀ f)) :=
  (DFunLike.congr_fun (continuedMap_eq hG hi hν I I' hζ n hn α hα K hK hPK B p z hz) f).trans
    ((continuedMap_comp_outer hG hi hν I I' hζ n hn α hα K hK hPK B p z hz f).trans
      (congrArg (fun x => (E₁).symm x)
        (continuedMap_comp_inner hG hi hν I I' hζ n hn α hα K hK hPK B p z hz f)))

set_option maxHeartbeats 700000 in
private theorem continuedMap_apply (f : SLevi(Bz(z))) :
    continued f = (e₁).symm (operator (e₀ f)) := by
  have h₀ : (E₀).toLinearEquiv = e₀ := leviInductionCongr_toLinearEquiv d₀ u₀ (radical_unimodular θs hG) e
  have h₁ : (E₁).toLinearEquiv = e₁ := leviInductionCongr_toLinearEquiv d₁ u₁ (radical_unimodular ψ hG) e
  calc
    _ = (E₁).symm (operator (E₀ f)) :=
      continuedMap_apply_raw hG hi hν I I' hζ n hn α hα K hK hPK B p z hz f
    _ = (E₁).symm (operator (e₀ f)) :=
      congrArg (fun x => (E₁).symm (operator x)) (DFunLike.congr_fun h₀ f)
    _ = _ := DFunLike.congr_fun (congrArg LinearEquiv.symm h₁) _

set_option maxHeartbeats 700000 in
private theorem compactFactorFullComparison (v : CompactInductionPicture dM K B) :
    ((κₛ).toLinearMap ∘ₗ (lowerEq).toLinearMap ∘ₗ Fcont ∘ₗ (κM).symm.toLinearMap) v =
      (b) ((e₁).symm (operator (e₀ (a v)))) := by
  have h₀ :
      ((κₛ).toLinearMap ∘ₗ (lowerEq).toLinearMap ∘ₗ Fcont ∘ₗ (κM).symm.toLinearMap) v =
        (b) (continued (a v)) := rfl
  exact h₀.trans (congrArg (b) (continuedMap_apply hG hi hν I I' hζ n hn α hα K hK hPK B p z hz _))

set_option maxHeartbeats 700000 in
private theorem compactFactorChartComparison (v : CompactInductionPicture dM K B) :
    (b) ((e₁).symm ((k₁).symm (P (k₀ (e₀ (a v)))))) =
      cFactorContinuedOnCompact hG hi hν I I' hζ n hn α hα K hK hPK B p z hz K' hK' hPK' v := by
  rfl

set_option maxHeartbeats 1000000 in
/-- Compact restriction after applying the descended map gives the continued compact factor. -/
theorem cFactorContinuedOnCompact_eq :
    (κₛ).toLinearMap ∘ₗ (lowerEq).toLinearMap ∘ₗ Fcont ∘ₗ (κM).symm.toLinearMap =
      cFactorContinuedOnCompact hG hi hν I I' hζ n hn α hα K hK hPK B p z hz K' hK' hPK' := by
  apply LinearMap.ext
  intro v
  let v₀ := e₀ (a v)
  let Q := (b) ∘ₗ (e₁).symm.toLinearMap
  have hcompact : k₁ (operator v₀) = P (k₀ v₀) := by
    have h := DFunLike.congr_fun
      (ContinuedPair.operator_compact ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B)) p ⟨par z, hz⟩)
      (k₀ v₀)
    change k₁ (operator ((k₀).symm (k₀ v₀))) = _ at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  calc
    _ = Q (operator v₀) :=
      compactFactorFullComparison hG hi hν I I' hζ n hn α hα K hK hPK B p z hz K' hK' hPK' v
    _ = Q ((k₁).symm (k₁ (operator v₀))) :=
      congrArg Q ((k₁).symm_apply_apply _).symm
    _ = Q ((k₁).symm (P (k₀ v₀))) := congrArg (fun x => Q ((k₁).symm x)) hcompact
    _ = _ := compactFactorChartComparison hG hi hν I I' hζ n hn α hα K hK hPK B p z hz K' hK' hPK' v

end Compact

end Continuation

end Langlands.HarishChandraSchwartz.WeakExpansion
