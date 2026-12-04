import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissibleProof
import Langlands.Representation.Plancherel.DynamicCommonLeviCompact

/-! # The canonical opposite scalar through a common-Levi pair of another base -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviPairCanonicalTransport

open Aubert.General Induction UnramifiedOperatorFamily StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviScalarAdmissibleProof
open StandardIntertwining.OrderedSubgroupFactorization Haar QuotientIntegration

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
  pairScalarPointTopology

/-- Borel structure on a subgroup, as in the constructions of the standard integrals. -/
local instance pairCanonicalSubgroupMeasurable {H : Type u} [Group H] [TopologicalSpace H]
    (U : Subgroup H) : MeasurableSpace U := borel _
local instance pairCanonicalSubgroupBorel {H : Type u} [Group H] [TopologicalSpace H]
    (U : Subgroup H) : BorelSpace U := ⟨rfl⟩
/-- Borel structure on a quotient `(U ∩ V) \ V`. -/
local instance pairCanonicalQuotientMeasurable {H : Type u} [Group H] [TopologicalSpace H]
    (U V : Subgroup H) : MeasurableSpace (QuotientSpace (U := U) V) := borel _
local instance pairCanonicalQuotientBorel {H : Type u} [Group H] [TopologicalSpace H]
    (U V : Subgroup H) : BorelSpace (QuotientSpace (U := U) V) := ⟨rfl⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "νL'" => (fun φ => (rationalNormCharacters L' φ).toMul)
set_option hygiene false in
local notation "νM'" =>
  (fun φ => (rationalNormCharacters L' φ).toMul.comp e'.symm.toMulEquiv.toMonoidHom)
set_option hygiene false in
local notation "hνM'" => (fun φ => (hν' φ).comp e'.symm.continuous)
set_option hygiene false in
local notation "hνχ" =>
  (fun a => (normCharacters_continuous χ a).comp (parameterHomeomorph χ).symm.continuous)
set_option hygiene false in
local notation "qF" => sourceQuotientMeasure K hK (radical ψ) U₁ (radical_isClosed ψ) hU₁
  (pairScalarRadicalCover ψ) hc₁
set_option hygiene false in
local notation "qR" => sourceQuotientMeasure K hK U₁ (radical ψ) hU₁ (radical_isClosed ψ)
  hc₁ (pairScalarRadicalCover ψ)
set_option hygiene false in
local notation "μ₀" => subgroupCompactOpenHaar K hK (radical ψ) (radical_isClosed ψ)
set_option hygiene false in
local notation "μ₁" => subgroupCompactOpenHaar K hK U₁ hU₁
set_option hygiene false in
local notation "ιF" => sourceIntersectionHaar K hK (radical ψ) U₁ (radical_isClosed ψ) hU₁
set_option hygiene false in
local notation "ιR" => sourceIntersectionHaar K hK U₁ (radical ψ) hU₁ (radical_isClosed ψ)
set_option hygiene false in
local notation "D₀" => commonDecomposition χ ψ hψ
set_option hygiene false in
local notation "ΩF" => standardIntertwiningFullDomainRegion D₀ (radical_isClosed ψ) U₁
  (parameterHomeomorph χ) (normCharacters χ) qF X
set_option hygiene false in
local notation "ΩR" => standardIntertwiningFullDomainRegion h₁ hU₁ (radical ψ)
  (parameterHomeomorph χ) (normCharacters χ) qR X
set_option hygiene false in
local notation "JF" => fun z => compactIntertwiningOperator D₀ (radical_isClosed ψ)
  (radical_unimodular ψ hG) K (parabolic_isClosed ψ) hK hPK' (leviNormCharacters χ) hνχ
  (commonProjection_continuous χ ψ hψ) h₁ hU₁ hδ₁ hP₁ hP₁K hr₁ (parameterTransport χ z.val) X
  (standardInductionIntertwinerFamily D₀ (radical_isClosed ψ) U₁ (parameterHomeomorph χ)
    (normCharacters χ) qF h₁ hU₁ μ₁ ιF hqF (levi_isClosed χ) hsqF X z)
set_option hygiene false in
local notation "JR" => fun z => compactIntertwiningOperator h₁ hU₁ hδ₁ K hP₁ hK hP₁K
  (leviNormCharacters χ) hνχ hr₁ D₀ (radical_isClosed ψ) (radical_unimodular ψ hG)
  (parabolic_isClosed ψ) hPK' (commonProjection_continuous χ ψ hψ)
  (parameterTransport χ z.val) X
  (standardInductionIntertwinerFamily h₁ hU₁ (radical ψ) (parameterHomeomorph χ)
    (normCharacters χ) qR D₀ (radical_isClosed ψ) μ₀ ιR hqR (levi_isClosed χ) hsqR X z)

set_option maxHeartbeats 1600000 in
/-- **Canonical data of `ψ` read on a common-Levi pair of another base `χ`.** The data of the
pair `(P(ψ), P(ψ⁻¹))` are stated over an arbitrary parameter group scheme `L'` and an arbitrary
subgroup `M'` equal to `M = Z_G(χ)(F)`, as in the proof of IV.3 (1). The target of the pair on
the side of `χ` is an arbitrary semidirect decomposition `P₁ = M U₁` with
`P₁ = P(ψ⁻¹)(F)` and `U₁ = U(ψ⁻¹)(F)`. After substituting these equalities the continuations
of `ψ` read back along `iso` continue the two compact families on the side of `χ`, and their
continued scalar, extracted by any normalized coefficient, transports to the canonical scalar
of `ψ`. -/
private theorem exists_pairContinuations_canonical
    (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (hPK' : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK' : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic ψ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (X : SmoothRep.{0, u, uV} ℂ (levi χ))
    {L' : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L'.X.left]
    (hp' : Continuous (rationalValuationImageProjection L'))
    (hL' : GroupScheme.IsConnectedReductive L') (iso : parameterScheme χ ≅ L')
    {M' : Subgroup (RationalPoint F G.X)}
    (h₀' : IsSemidirectDecomposition (parabolic ψ) M' (radical ψ))
    (h₁' : IsSemidirectDecomposition (oppositeParabolic ψ) M' (oppositeRadical ψ))
    (hr₀' : Continuous h₀'.projection) (hr₁' : Continuous h₁'.projection)
    (hM' : IsClosed (M' : Set (RationalPoint F G.X)))
    (hsq₁₀' : SquaredModulusCompatibility h₀' (radical_isClosed ψ) h₁'
      (oppositeRadical_isClosed ψ))
    (hsq₀₁' : SquaredModulusCompatibility h₁' (oppositeRadical_isClosed ψ) h₀'
      (radical_isClosed ψ))
    (e' : GroupScheme.rationalPoints L' ≃ₜ* M')
    (hν' : ∀ φ, Continuous (rationalNormCharacters L' φ).toMul)
    (f : levi χ ≃ₜ* M') (hf : ∀ m, (f m : RationalPoint F G.X) = m)
    (he' : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = f (parameterHomeomorph χ y))
    (A' : SmoothRep.{0, u, uV} ℂ M') (hA' : A' = SmoothRep.pullback f.symm X)
    (p' : RationalOperatorContinuationData
      (standardIntertwiningFullDomainRegion h₀' (radical_isClosed ψ) (oppositeRadical ψ) e' νL'
        (forwardQuotientMeasure ψ K hK) A')
      (fun z => compactIntertwiningOperator h₀' (radical_isClosed ψ) (radical_unimodular ψ hG) K
        (parabolic_isClosed ψ) hK hPK' νM' hνM' hr₀'
        h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG)
        (oppositeParabolic_isClosed ψ) hOppK' hr₁'
        (unramifiedCharactersHomeomorph e' νL' z.val) A'
        (standardInductionIntertwinerFamily h₀' (radical_isClosed ψ) (oppositeRadical ψ) e' νL'
          (forwardQuotientMeasure ψ K hK) h₁' (oppositeRadical_isClosed ψ)
          (oppositeRadicalHaar ψ K hK) (forwardIntersectionHaar ψ K hK)
          (forwardQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀' A' z)))
    (q' : RationalOperatorContinuationData
      (standardIntertwiningFullDomainRegion h₁' (oppositeRadical_isClosed ψ) (radical ψ) e' νL'
        (reverseQuotientMeasure ψ K hK) A')
      (fun z => compactIntertwiningOperator h₁' (oppositeRadical_isClosed ψ)
        (oppositeRadical_unimodular ψ hG) K (oppositeParabolic_isClosed ψ) hK hOppK' νM' hνM'
        hr₁' h₀' (radical_isClosed ψ) (radical_unimodular ψ hG) (parabolic_isClosed ψ) hPK' hr₀'
        (unramifiedCharactersHomeomorph e' νL' z.val) A'
        (standardInductionIntertwinerFamily h₁' (oppositeRadical_isClosed ψ) (radical ψ) e' νL'
          (reverseQuotientMeasure ψ K hK) h₀' (radical_isClosed ψ)
          (radicalHaar ψ K hK) (reverseIntersectionHaar ψ K hK)
          (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₀₁' A' z)))
    {DForward' DReverse' : Set (unramifiedCharacters νL')}
    (hDForward' : IsOpen DForward') (hneForward' : DForward'.Nonempty)
    (hDForwardΩ' : DForward' ⊆ standardIntertwiningFullDomainRegion h₀' (radical_isClosed ψ)
      (oppositeRadical ψ) e' νL' (forwardQuotientMeasure ψ K hK) A')
    (hDReverse' : IsOpen DReverse') (hneReverse' : DReverse'.Nonempty)
    (hDReverseΩ' : DReverse' ⊆ standardIntertwiningFullDomainRegion h₁'
      (oppositeRadical_isClosed ψ) (radical ψ) e' νL' (reverseQuotientMeasure ψ K hK) A')
    {D' : Set (unramifiedCharacters νL')} (hD' : IsOpen D') (hne' : D'.Nonempty)
    (hi' : ∀ z ∈ D', (UnramifiedLeviInduction h₀' (radical_isClosed ψ) νM'
      (unramifiedCharactersHomeomorph e' νL' z) A').IsIrreducible)
    (hMeq : M' = levi χ)
    {P₁ U₁ : Subgroup (RationalPoint F G.X)}
    (h₁ : IsSemidirectDecomposition P₁ (levi χ) U₁)
    (hU₁ : IsClosed (U₁ : Set (RationalPoint F G.X))) (hδ₁ : IsUnimodularModulus U₁ hU₁)
    (hP₁ : IsClosed (P₁ : Set (RationalPoint F G.X)))
    (hP₁K : ∀ g : RationalPoint F G.X,
      ∃ p : P₁, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hr₁ : Continuous h₁.projection)
    (hc₁ : ∀ x : U₁, ∃ C : OpenSubgroup U₁, IsCompact (C : Set U₁) ∧ x ∈ C)
    [IsMulRightInvariant μ₁] [IsMulRightInvariant ιF] [IsMulRightInvariant ιR]
    (hqF : IsCompatible ((radical ψ).subgroupOf U₁) μ₁ ιF qF)
    (hqR : IsCompatible (U₁.subgroupOf (radical ψ)) μ₀ ιR qR)
    (hsqF : SquaredModulusCompatibility D₀ (radical_isClosed ψ) h₁ hU₁)
    (hsqR : SquaredModulusCompatibility h₁ hU₁ D₀ (radical_isClosed ψ))
    (hP₁eq : P₁ = oppositeParabolic ψ) (hU₁eq : U₁ = oppositeRadical ψ) :
    ∃ (p : RationalOperatorContinuationData ΩF JF)
      (q : RationalOperatorContinuationData ΩR JR)
      (D E : Set (unramifiedCharacters (normCharacters χ))),
      IsOpen D ∧ D.Nonempty ∧ D ⊆ ΩF ∧ IsOpen E ∧ E.Nonempty ∧ E ⊆ ΩR ∧
      ∀ (hΩ : (ΩF).Nonempty) (hΛ : (ΩR).Nonempty) (v : CompactInductionPicture D₀ K X)
        (ℓ : CompactInductionPicture D₀ K X →ₗ[ℂ] ℂ), ℓ v = 1 →
        standardInductionCompositeCanonicalRationalScalar L' hp' hL'
            h₀' (radical_isClosed ψ) (radical_unimodular ψ hG)
            h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG) K hK
            (parabolic_isClosed ψ) (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁'
            e' hν' A'
            (forwardQuotientMeasure ψ K hK) (reverseQuotientMeasure ψ K hK)
            (radicalHaar ψ K hK) (oppositeRadicalHaar ψ K hK)
            (forwardIntersectionHaar ψ K hK) (reverseIntersectionHaar ψ K hK)
            (forwardQuotientMeasure_isCompatible ψ K hK)
            (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀' hsq₀₁'
            p' q' hneForward' hDForwardΩ' hneReverse' hDReverseΩ' hne' hi' =
          rationalUnramifiedFunctionFieldEquiv (parameterProjection_continuous χ)
            (parameterScheme_isConnectedReductive χ hG) hp' hL' iso
            (continuedCompositeRationalScalar (parameterScheme χ)
              (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
              p q hΩ hΛ v ℓ) := by
  subst M'
  obtain rfl : f = ContinuousMulEquiv.refl (levi χ) :=
    ContinuousMulEquiv.ext fun m => Subtype.ext (hf m)
  have hA : A' = X := hA'.trans (pairScalar_pullback_refl X)
  clear hA'
  subst A'
  subst hP₁eq hU₁eq
  have he'' : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = parameterHomeomorph χ y :=
    fun y => (he' y).trans (ContinuousMulEquiv.refl_apply (levi χ) _)
  let pT := inverseTransportContinuation h₀' (radical_isClosed ψ) (radical_unimodular ψ hG)
    h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG) K hK
    (parabolic_isClosed ψ) (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁'
    (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' X
    (forwardQuotientMeasure ψ K hK) (oppositeRadicalHaar ψ K hK)
    (forwardIntersectionHaar ψ K hK) (forwardQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀'
    iso he'' p'
  let qT := inverseTransportContinuation h₁' (oppositeRadical_isClosed ψ)
    (oppositeRadical_unimodular ψ hG) h₀' (radical_isClosed ψ) (radical_unimodular ψ hG) K hK
    (oppositeParabolic_isClosed ψ) (parabolic_isClosed ψ) hOppK' hPK' hr₁' hr₀'
    (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' X
    (reverseQuotientMeasure ψ K hK) (radicalHaar ψ K hK)
    (reverseIntersectionHaar ψ K hK) (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₀₁'
    iso he'' q'
  have hRinv := map_continuous (rationalUnramifiedCharacterTransport iso)
  refine ⟨pT, qT, _, _, hDForward'.preimage hRinv, transport_preimage_nonempty iso hneForward',
    transport_preimage_subset h₀' (radical_isClosed ψ) (parameterHomeomorph χ) e' X
      (forwardQuotientMeasure ψ K hK) iso he'' hDForwardΩ',
    hDReverse'.preimage hRinv, transport_preimage_nonempty iso hneReverse',
    transport_preimage_subset h₁' (oppositeRadical_isClosed ψ) (parameterHomeomorph χ) e' X
      (reverseQuotientMeasure ψ K hK) iso he'' hDReverseΩ', fun hΩ hΛ v ℓ hℓ => ?_⟩
  rw [standardInductionCompositeCanonicalRationalScalar_eq_extraction L' hp' hL'
    h₀' (radical_isClosed ψ) (radical_unimodular ψ hG)
    h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG) K hK
    (parabolic_isClosed ψ) (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁' e' hν' X
    (forwardQuotientMeasure ψ K hK) (reverseQuotientMeasure ψ K hK)
    (radicalHaar ψ K hK) (oppositeRadicalHaar ψ K hK)
    (forwardIntersectionHaar ψ K hK) (reverseIntersectionHaar ψ K hK)
    (forwardQuotientMeasure_isCompatible ψ K hK)
    (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀' hsq₀₁'
    p' q' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ' hD' hne' hi'
    v ℓ hℓ]
  exact continuedCompositeRationalScalar_transport (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) hp' hL' iso pT qT hΩ hΛ p' q'
    (fun z hz => (standardIntertwiningFullDomainRegion_restrict_iff h₀' (radical_isClosed ψ)
      (parameterHomeomorph χ) e' X (forwardQuotientMeasure ψ K hK) iso he'' z).mp hz)
    (fun z => standardInductionIntertwinerFamily_compact_restrict h₀' (radical_isClosed ψ)
      (radical_unimodular ψ hG) h₁' (oppositeRadical_isClosed ψ)
      (oppositeRadical_unimodular ψ hG) K hK (parabolic_isClosed ψ)
      (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁' (parameterHomeomorph χ)
      (normCharacters_continuous χ) e' hν' X (forwardQuotientMeasure ψ K hK)
      (oppositeRadicalHaar ψ K hK) (forwardIntersectionHaar ψ K hK)
      (forwardQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀' iso he'' z)
    (fun z hz => (standardIntertwiningFullDomainRegion_restrict_iff h₁'
      (oppositeRadical_isClosed ψ) (parameterHomeomorph χ) e' X
      (reverseQuotientMeasure ψ K hK) iso he'' z).mp hz)
    (fun z => standardInductionIntertwinerFamily_compact_restrict h₁'
      (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG) h₀' (radical_isClosed ψ)
      (radical_unimodular ψ hG) K hK (oppositeParabolic_isClosed ψ) (parabolic_isClosed ψ)
      hOppK' hPK' hr₁' hr₀' (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' X
      (reverseQuotientMeasure ψ K hK) (radicalHaar ψ K hK) (reverseIntersectionHaar ψ K hK)
      (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₀₁' iso he'' z)
    hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ' v ℓ

/-- **The canonical opposite scalar of `ψ` as a common-Levi pair composite on the base `χ`.**
Let `ψ` and `ψ'` have the centralizer `M` of `χ`, with `P(ψ') = P(ψ)⁻` and `U(ψ') = U(ψ)⁻`
as subgroups of `G(F)`. For any continuations `p`, `q` of the actual compact pair families
`J_{P(ψ')|P(ψ)}` and `J_{P(ψ)|P(ψ')}` on a representation `X` of `M(F)`, and any normalized
compact coefficient `(v, ℓ)`, the canonical rational scalar of `(P(ψ), P(ψ⁻¹))` on `X`, viewed
as a representation of `Z_G(ψ)(F)`, is the transport along `parameterChangeIso χ ψ hψ` of the
fraction extracted from the continued composite `q ∘ p`. -/
theorem conditionalCanonicalRationalScalar_change_eq_pairComposite
    (χ ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
    (hpar : parabolic ψ' = oppositeParabolic ψ) (hrad : radical ψ' = oppositeRadical ψ)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (hPK' : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK' : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic ψ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hψ'K : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ', ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
      (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
    (hδ' : SquaredModulusCompatibility (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
      (commonDecomposition χ ψ hψ) (radical_isClosed ψ))
    (X : SmoothRep.{0, u, uV} ℂ (levi χ))
    (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' X)
      (compactFamily χ hG K hK ψ hψ hPK' ψ' hψ' hψ'K hδ X))
    (q : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ X)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hPK' hδ' X))
    {D E : Set (unramifiedCharacters (normCharacters χ))}
    (hneD : D.Nonempty) (hDΩ : D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' X)
    (hneE : E.Nonempty) (hEΛ : E ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ X)
    (p' : ForwardContinuation ψ hRefl hCST hG K hK hPK' hOppK' (changeRepresentation χ ψ hψ X))
    (q' : ReverseContinuation ψ hRefl hCST hG K hK hPK' hOppK' (changeRepresentation χ ψ hψ X))
    {DForward' DReverse' : Set (unramifiedCharacters (normCharacters ψ))}
    (hDForward' : IsOpen DForward') (hneForward' : DForward'.Nonempty)
    (hDForwardΩ' : DForward' ⊆ forwardFullDomainRegion ψ K hK (changeRepresentation χ ψ hψ X))
    (hDReverse' : IsOpen DReverse') (hneReverse' : DReverse'.Nonempty)
    (hDReverseΩ' : DReverse' ⊆ reverseFullDomainRegion ψ K hK (changeRepresentation χ ψ hψ X))
    {D' : Set (unramifiedCharacters (normCharacters ψ))} (hD' : IsOpen D') (hne' : D'.Nonempty)
    (hi' : ∀ z ∈ D',
      (UnramifiedLeviInduction (decomposition ψ) (radical_isClosed ψ)
        (leviNormCharacters ψ) (parameterTransport ψ z)
        (changeRepresentation χ ψ hψ X)).IsIrreducible)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K X)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K X →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1) :
    conditionalCanonicalRationalScalar ψ hRefl hCST hG K hK hPK' hOppK'
        (changeRepresentation χ ψ hψ X)
        p' q' hneForward' hDForwardΩ' hneReverse' hDReverseΩ' hne' hi' =
      rationalUnramifiedFunctionFieldEquiv
        (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
        (parameterProjection_continuous ψ) (parameterScheme_isConnectedReductive ψ hG)
        (parameterChangeIso χ ψ hψ)
        (continuedCompositeRationalScalar (parameterScheme χ) (parameterProjection_continuous χ)
          (parameterScheme_isConnectedReductive χ hG) p q (hneD.mono hDΩ) (hneE.mono hEΛ)
          v ℓ) := by
  obtain ⟨pT, qT, D₁, E₁, hD₁, hneD₁, hD₁Ω, hE₁, hneE₁, hE₁Λ, h⟩ :=
    exists_pairContinuations_canonical χ ψ hG hψ K hK hPK' hOppK' X
      (parameterProjection_continuous ψ) (parameterScheme_isConnectedReductive ψ hG)
      (parameterChangeIso χ ψ hψ) (decomposition ψ) (oppositeDecomposition ψ)
      (projection_continuous ψ) (oppositeProjection_continuous ψ) (levi_isClosed ψ)
      (conditionalSquaredModulus ψ hRefl hCST hG)
      (conditionalReverseSquaredModulus ψ hRefl hCST hG)
      (parameterHomeomorph ψ) (normCharacters_continuous ψ)
      (leviChange χ ψ hψ) (leviChange_apply_coe χ ψ hψ)
      (parameterHomeomorph_parameterChangeIso χ ψ hψ) (changeRepresentation χ ψ hψ X) rfl
      p' q' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ' hD' hne' hi'
      (Subgroup.ext (changeLevi_mem_iff χ ψ hψ)) (commonDecomposition χ ψ' hψ')
      (radical_isClosed ψ') (radical_unimodular ψ' hG) (parabolic_isClosed ψ') hψ'K
      (commonProjection_continuous χ ψ' hψ') (pairScalarRadicalCover ψ')
      (pairQuotientMeasure_isCompatible K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ' ψ)
      hδ hδ' hpar hrad
  refine (h (hneD.mono hDΩ) (hneE.mono hEΛ) v ℓ hℓ).trans (congrArg _ ?_)
  exact continuedCompositeRationalScalar_continuation_independent (parameterScheme χ)
    (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
    pT qT p q hD₁ hneD₁ hD₁Ω hE₁ hneE₁ hE₁Λ v ℓ

end Langlands.Plancherel.DynamicCommonLeviPairCanonicalTransport
