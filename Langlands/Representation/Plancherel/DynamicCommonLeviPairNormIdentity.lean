import Langlands.Representation.Plancherel.DynamicCommonLeviPairDual
import Langlands.Representation.Plancherel.DynamicOppositeUnitaryNonnegativity

/-! # The norm identity for a common-Levi pair of opposite parabolics -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviPairNormIdentity

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Borel structure on the literal Levi. -/
local instance pairNormLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance pairNormLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance pairNormLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance pairNormLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance pairNormRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance pairNormRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance pairNormRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance pairNormRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance pairNormIntersectionMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance pairNormIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance pairNormQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance pairNormQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (QuotientSpace (U := radical ψ) (radical ψ')) := ⟨rfl⟩

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "h₀" => commonDecomposition χ ψ hψ
set_option hygiene false in
local notation "h₁" => commonDecomposition χ ψ' hψ'
set_option hygiene false in
local notation "hνχ" =>
  (fun a => (normCharacters_continuous χ a).comp (parameterHomeomorph χ).symm.continuous)

variable (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hbot : radical ψ ⊓ radical ψ' = ⊥)
  (hrec : ∀ m : levi χ,
    HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
        (h₀).levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
        (h₁).levi_le_normalizer m = 1)
  (hδ : SquaredModulusCompatibility (h₀) (radical_isClosed ψ) (h₁) (radical_isClosed ψ'))
  (hδ' : SquaredModulusCompatibility (h₁) (radical_isClosed ψ') (h₀) (radical_isClosed ψ))

include hG hbot hrec in
/-- **Hermitian adjunction for a common-Levi pair** (Waldspurger IV.1 (11), Hermitian form used
in the proof of IV.3 (6)). If `K` is stable under the two Levi projections, the compact integral
from `P(ψ)` to `P(ψ')` at `z` and the compact integral back at `z† = z̄⁻¹` are adjoint for the
compact Hermitian pairings `∫_K b(φ(k), φ'(k)) dk`. -/
theorem compactFamily_hermitianAdjunction
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (b : InvariantPositiveForm A.representation)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (hz : unramifiedConjInv (normCharacters χ) z.val ∈
      pairFullDomainRegion χ K hK ψ' hψ' ψ A)
    (φ : CompactInductionPicture (h₀) K A) (φ' : CompactInductionPicture (h₁) K A) :
    compactPictureHermitianPairing (h₁) K hK A b
        (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z φ) φ' =
      compactPictureHermitianPairing (h₀) K hK A b φ
        (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A ⟨_, hz⟩ φ') := by
  have hMr : (subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (levi_modularCharacter_eq_one χ hG) _
  exact compactPicture_adjunction (h₀) (radical_isClosed ψ)
    (radical_unimodular ψ hG) K (parabolic_isClosed ψ) hK hψK (leviNormCharacters χ) hνχ
    (commonProjection_continuous χ ψ hψ) (h₁) (radical_isClosed ψ')
    (radical_unimodular ψ' hG) (parabolic_isClosed ψ') hψ'K
    (commonProjection_continuous χ ψ' hψ') b hbot hKsplit hK'split hrec
    (μM := subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ))
    (subgroupCompactOpenHaar_mass K hK _ _)
    (μU := radicalHaar ψ K hK) (subgroupCompactOpenHaar_mass K hK _ _)
    (μU' := radicalHaar ψ' K hK) (subgroupCompactOpenHaar_mass K hK _ _)
    (μI := pairIntersectionHaar K hK ψ ψ') (sourceIntersectionHaar_univ K hK _ _ _ _ hbot)
    (μI' := pairIntersectionHaar K hK ψ' ψ)
    (sourceIntersectionHaar_univ K hK _ _ _ _ ((inf_comm _ _).trans hbot))
    (pairQuotientMeasure_isCompatible K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ' ψ)
    (parameterTransport χ z.val)
    (parameterTransport χ (unramifiedConjInv (normCharacters χ) z.val))
    (conj_parameterTransport_mul_conjInv χ z.val)
    (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z)
    (pairFamily χ K hK ψ' hψ' ψ hψ hδ' A ⟨_, hz⟩)
    (pairFamily_spec χ K hK ψ hψ ψ' hψ' hδ A z)
    (pairFamily_spec χ K hK ψ' hψ' ψ hψ hδ' A ⟨_, hz⟩) φ φ'

set_option maxHeartbeats 1600000 in
include hG hψK hψ'K hbot hrec in
/-- **The norm identity at a self-dual regular parameter.** Let `A` be admissible with an
invariant positive definite form, `K` stable under the two Levi projections, and `p`, `q`
continuations of the compact integrals from `P(ψ)` to `P(ψ')` and back. Assume that `p` and `q`
are regular at a parameter `y` with `y† = y` and that `q(y) ∘ p(y) = s`. Then
`(p(y) φ, p(y) φ) = s (φ, φ)` for every compact vector `φ`. -/
theorem continuedOperator_pairing_self
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' A)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A))
    (q : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ A)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A))
    {D : Set (unramifiedCharacters (normCharacters χ))} (hD : IsOpen D) (hne : D.Nonempty)
    (hDΩ : D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' A)
    {y : unramifiedCharacters (normCharacters χ)}
    (hy : unramifiedConjInv (normCharacters χ) y = y)
    (hyp : y ∈ p.regularRegion) (hyq : y ∈ q.regularRegion) (s : ℂ)
    (hs : (q.continuedOperator ⟨y, hyq⟩).comp (p.continuedOperator ⟨y, hyp⟩) =
      s • LinearMap.id)
    (φ : CompactInductionPicture (h₀) K A) :
    compactPictureHermitianPairing (h₁) K hK A b (p.continuedOperator ⟨y, hyp⟩ φ)
        (p.continuedOperator ⟨y, hyp⟩ φ) =
      s * compactPictureHermitianPairing (h₀) K hK A b φ φ := by
  have hdag : ∀ w ∈ D, unramifiedConjInv (normCharacters χ) w ∈
      pairFullDomainRegion χ K hK ψ' hψ' ψ A := fun w hw =>
    conjInv_mem_pairFullDomainRegion χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot hrec hδ' A hA b
      (hDΩ hw)
  have hz : unramifiedConjInv (normCharacters χ) (⟨y, hyp⟩ : p.regularRegion).val ∈
      q.regularRegion := by
    change unramifiedConjInv (normCharacters χ) y ∈ q.regularRegion
    rw [hy]
    exact hyq
  have h := continuedOperator_adjoint (parameterScheme χ) (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG)
    (compactPictureSesq (h₀) K hK A b) (compactPictureSesq (h₁) K hK A b) p q hD hne hDΩ hdag
    (fun w hw v w' => compactFamily_hermitianAdjunction χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot
      hrec hδ hδ' hKsplit hK'split A b ⟨w, hDΩ hw⟩ (hdag w hw) v w')
    ⟨y, hyp⟩ hz φ (p.continuedOperator ⟨y, hyp⟩ φ)
  rw [compactPictureSesq_apply, compactPictureSesq_apply] at h
  rw [h, continuedOperator_congr (parameterScheme χ) q hz hyq hy]
  have hsφ := LinearMap.congr_fun hs φ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hsφ
  rw [hsφ]
  exact compactPictureHermitianPairing_smul_right (h₀) K hK A b s φ φ

end Langlands.Plancherel.DynamicCommonLeviPairNormIdentity
