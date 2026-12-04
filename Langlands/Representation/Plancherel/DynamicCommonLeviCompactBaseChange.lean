import Langlands.Representation.Plancherel.DynamicCommonLeviContinuation
import Langlands.Representation.Plancherel.ActualCommonLeviTensor
import Langlands.Representation.Plancherel.ContinuedIntertwiningBaseChange
import Langlands.Representation.Plancherel.RationalOperatorContinuationAlgebra

/-! # Base change of full-domain compact continuations -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types true

universe u uV uW

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviCompact

open Aubert.General Induction StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition UnramifiedOperatorFamily
open ActualCommonLeviTensor (twistObject)

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
  {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)}
  (τ : unramifiedCharacters (normCharacters χ))
  (e : (twistObject χ τ A).representation.Equiv B.representation)

set_option hygiene false in
local notation "D₀" => commonDecomposition χ ψ hψ
set_option hygiene false in
local notation "D₁" => commonDecomposition χ ψ' hψ'
set_option hygiene false in
local notation "hU₀" => radical_isClosed ψ
set_option hygiene false in
local notation "hU₁" => radical_isClosed ψ'
set_option hygiene false in
local notation "Ω" => pairFullDomainRegion χ K hK ψ hψ ψ'
set_option hygiene false in
local notation "J" => compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ
set_option hygiene false in
local notation "ν" => normCharacters χ
set_option hygiene false in
local notation "νM" => leviNormCharacters χ
set_option hygiene false in
local notation "hν" => DynamicOppositeCanonicalScalar.normCharacters_continuous χ
set_option hygiene false in
local notation "hνM" => fun i => (hν i).comp (parameterHomeomorph χ).symm.continuous
set_option hygiene false in
local notation "qν" => pairQuotientMeasure K hK ψ ψ'
set_option hygiene false in
local notation "μU" => radicalHaar ψ' K hK
set_option hygiene false in
local notation "μI" => pairIntersectionHaar K hK ψ ψ'
set_option hygiene false in
local notation "hμ" => pairQuotientMeasure_isCompatible K hK ψ ψ'

include e in
/-- Translation by a fixed inducing twist gives exactly the full domain on
the new inducing representative. -/
theorem pairFullDomainRegion_baseChange_iff (z : unramifiedCharacters ν) :
    τ * z ∈ Ω A ↔ z ∈ Ω B :=
  standardIntertwiningFullDomainRegion_translation_iff D₀ hU₀ (radical ψ')
    (parameterHomeomorph χ) ν qν τ z e

/-- The compact vector equivalence for a fixed twist and inducing isomorphism
acts pointwise on the values of the compact section. -/
abbrev compactBaseChange :
    CompactInductionPicture D₀ K A ≃ₗ[ℂ] CompactInductionPicture D₀ K B :=
  (compactInductionBaseChangeEquiv D₀ K (parabolic_isClosed ψ) hK νM hνM
    (commonProjection_continuous χ ψ hψ) (parameterTransport χ τ) e).toLinearEquiv

set_option hygiene false in
local notation "E₀" => compactBaseChange χ K hK ψ hψ τ e
set_option hygiene false in
local notation "E₁" => compactBaseChange χ K hK ψ' hψ' τ e

/-- The original common-Levi integral in the compact picture commutes with
the fixed twisting equivalence at every point of the full domain. -/
theorem compactFamily_baseChange (z : Ω B) (f : CompactInductionPicture D₀ K A) :
    J B z (E₀ f) =
      E₁ (J A ⟨τ * z.val,
        (pairFullDomainRegion_baseChange_iff χ K hK ψ hψ ψ' τ e z.val).mpr z.property⟩ f) := by
  let x : Ω A := ⟨τ * z.val,
    (pairFullDomainRegion_baseChange_iff χ K hK ψ hψ ψ' τ e z.val).mpr z.property⟩
  exact (compactIntertwiningOperator_transportedBaseChange_iff
    (parameterHomeomorph χ) ν D₀ hU₀ (radical_unimodular ψ hG) K
    (parabolic_isClosed ψ) hK hψK hν (commonProjection_continuous χ ψ hψ)
    D₁ hU₁ (radical_unimodular ψ' hG) (parabolic_isClosed ψ') hψ'K
    (commonProjection_continuous χ ψ' hψ') τ z.val e
    (pairFamily χ K hK ψ hψ ψ' hψ' hδ A x) (pairFamily χ K hK ψ hψ ψ' hψ' hδ B z)).mp
    (standardInductionIntertwinerFamily_natural D₀ hU₀ (radical ψ')
      (parameterHomeomorph χ) ν qν D₁ hU₁ μU μI hμ (levi_isClosed χ) hδ τ z.val e z.property)
    f

/-- Transport a chosen full-domain continuation to an equivalent translated
inducing representative. The denominator is translated in the same chart. -/
def compactContinuation_baseChange (p : RationalOperatorContinuationData (Ω A) (J A)) :
    RationalOperatorContinuationData (Ω B) (J B) := by
  let p' := (p.translation τ).restrict (show Ω B ⊆
      (unramifiedParameterTranslation ν τ) ⁻¹' Ω A from
    fun z hz => (pairFullDomainRegion_baseChange_iff χ K hK ψ hψ ψ' τ e z).mpr hz)
  refine (p'.map (E₀).symm.toLinearMap (E₁).toLinearMap).ofFamilyEq fun z => ?_
  apply LinearMap.ext
  intro v
  exact (compactFamily_baseChange χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ τ e z
    ((E₀).symm v)).symm.trans (congrArg (J B z) ((E₀).apply_symm_apply v))

theorem compactContinuation_baseChange_regularRegion
    (p : RationalOperatorContinuationData (Ω A) (J A)) :
    (compactContinuation_baseChange χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ τ e p).regularRegion =
      (unramifiedParameterTranslation ν τ) ⁻¹' p.regularRegion := rfl

end Langlands.Plancherel.DynamicCommonLeviCompact
