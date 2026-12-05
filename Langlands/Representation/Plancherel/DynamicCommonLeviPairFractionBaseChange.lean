import Langlands.Representation.Plancherel.DynamicCommonLeviCompactBaseChange
import Langlands.Representation.Plancherel.ContinuedIntertwiningScalarBaseChange

/-! # The round-trip fraction of a common-Levi pair under a twist of the base -/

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

variable (hδ' : SquaredModulusCompatibility (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ))

set_option hygiene false in
local notation "Ω" => pairFullDomainRegion χ K hK ψ hψ ψ'
set_option hygiene false in
local notation "Λ" => pairFullDomainRegion χ K hK ψ' hψ' ψ
set_option hygiene false in
local notation "J" => compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ
set_option hygiene false in
local notation "J'" => compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ'
set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "hpχ" => parameterProjection_continuous χ
set_option hygiene false in
local notation "hLχ" => parameterScheme_isConnectedReductive χ hG

set_option maxHeartbeats 3200000 in
/-- **The round-trip fraction under a twist of the base.** Let `e` identify the twist of `A` by
`τ` with `B`. Let `p₁`, `p₂` be full-domain continuations of the compact integrals from `P(ψ)`
to `P(ψ')` and back on `A`, with nonempty open subsets of their domains, whose round trip
`p₂ ∘ p₁` is scalar on a nonempty open set. Then for any full-domain continuations `p₁'`, `p₂'`
on `B` and normalized coefficients, the fraction extracted from `p₂' ∘ p₁'` is the translate by
`τ` of the fraction extracted from `p₂ ∘ p₁`. -/
theorem continuedCompositeRationalScalar_pair_baseChange
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (B : SmoothRep.{0, u, uW} ℂ (levi χ))
    (τ : unramifiedCharacters (normCharacters χ))
    (e : (twistObject χ τ A).representation.Equiv B.representation)
    (p₁ : RationalOperatorContinuationData (Ω A) (J A))
    (p₂ : RationalOperatorContinuationData (Λ A) (J' A))
    {D₁ D₂ U : Set (unramifiedCharacters (normCharacters χ))}
    (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Ω A)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty) (hD₂Λ : D₂ ⊆ Λ A)
    (hU : IsOpen U) (hneU : U.Nonempty)
    (hscalar : ∀ y : ↥(p₁.regularRegion ∩ p₂.regularRegion), y.val ∈ U →
      ∃ c : ℂ, p₁.continuedComposite p₂ y = c • LinearMap.id)
    (p₁' : RationalOperatorContinuationData (Ω B) (J B))
    (p₂' : RationalOperatorContinuationData (Λ B) (J' B))
    (hΩ' : (Ω B).Nonempty) (hΛ' : (Λ B).Nonempty)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K A)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K A →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (w : CompactInductionPicture (commonDecomposition χ ψ hψ) K B)
    (m : CompactInductionPicture (commonDecomposition χ ψ hψ) K B →ₗ[ℂ] ℂ) (hm : m w = 1) :
    continuedCompositeRationalScalar Lχ hpχ hLχ p₁' p₂' hΩ' hΛ' w m =
      rationalUnramifiedFunctionFieldTranslation Lχ hpχ hLχ τ
        (continuedCompositeRationalScalar Lχ hpχ hLχ p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Λ)
          v ℓ) := by
  let t := unramifiedParameterTranslation (normCharacters χ) τ
  have hpre {D : Set (unramifiedCharacters (normCharacters χ))} (hne : D.Nonempty) :
      (t ⁻¹' D).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨t.symm y, by simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply]⟩
  have hDΩ : t ⁻¹' D₁ ⊆ t ⁻¹' Ω A := fun y hy => hD₁Ω hy
  have hDΩ' : t ⁻¹' D₁ ⊆ Ω B := fun y hy =>
    (pairFullDomainRegion_baseChange_iff χ K hK ψ hψ ψ' τ e y).mp (hD₁Ω hy)
  have hEΛ : t ⁻¹' D₂ ⊆ t ⁻¹' Λ A := fun y hy => hD₂Λ hy
  have hEΛ' : t ⁻¹' D₂ ⊆ Λ B := fun y hy =>
    (pairFullDomainRegion_baseChange_iff χ K hK ψ' hψ' ψ τ e y).mp (hD₂Λ hy)
  have hnatA : ∀ y (hy : y ∈ t ⁻¹' D₁),
      (J B ⟨y, hDΩ' hy⟩).comp (compactBaseChange χ K hK ψ hψ τ e).toLinearMap =
        (compactBaseChange χ K hK ψ' hψ' τ e).toLinearMap.comp (J A ⟨τ * y, hDΩ hy⟩) :=
    fun y hy => LinearMap.ext fun f =>
      compactFamily_baseChange χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ τ e ⟨y, hDΩ' hy⟩ f
  have hnatB : ∀ y (hy : y ∈ t ⁻¹' D₂),
      (J' B ⟨y, hEΛ' hy⟩).comp (compactBaseChange χ K hK ψ' hψ' τ e).toLinearMap =
        (compactBaseChange χ K hK ψ hψ τ e).toLinearMap.comp (J' A ⟨τ * y, hEΛ hy⟩) :=
    fun y hy => LinearMap.ext fun f =>
      compactFamily_baseChange χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' τ e ⟨y, hEΛ' hy⟩ f
  exact continuedCompositeRationalScalar_base_independent Lχ hpχ hLχ p₁ p₂ τ p₁' p₂'
    (compactBaseChange χ K hK ψ hψ τ e) (compactBaseChange χ K hK ψ' hψ' τ e)
    (hD₁.preimage t.continuous) (hpre hne₁) hDΩ hDΩ'
    (hD₂.preimage t.continuous) (hpre hne₂) hEΛ hEΛ' hnatA hnatB
    hU hneU hscalar v ℓ hℓ w m hm

end Langlands.Plancherel.DynamicCommonLeviCompact
