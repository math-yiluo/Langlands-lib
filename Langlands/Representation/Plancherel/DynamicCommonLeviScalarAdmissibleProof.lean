import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissible
import Langlands.Representation.Plancherel.DynamicCommonLeviTripleDomain
import Langlands.Representation.Plancherel.StandardInductionCanonicalScalarComposition
import Langlands.Representation.Plancherel.DynamicOppositePairScalarProof
import Langlands.Representation.Plancherel.DynamicCommonLeviCompositionProof
import Langlands.Representation.Plancherel.DynamicCommonLeviFactorizationProof
import Langlands.Representation.Plancherel.DynamicCommonLeviContinuationProof
import Langlands.Representation.Plancherel.DynamicContinuationOpenFullDomain
import Langlands.Representation.Plancherel.DynamicOppositeConjugationScalar

/-! # Proof of IV.3 (1) for admissible inducing representations of finite length

Waldspurger 2003, IV.3 (1) (printed pp.285–286): `j_P` does not depend on `P ∈ P(M)`. The theorem
`Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible` proves
`ConditionalDynamicCommonLeviScalarAdmissibleStatement`. For `P = P(χ)`, `P' = P(ψ)` and their
opposites, the eight composition identities `J_{P''|P'} J_{P'|P} = J_{P''|P}` (IV.1 (12)) are
proved on nonempty open sets given by `DynamicCommonLeviTripleDomain`, with continuations of the
eight cross integrals (Théorème IV.1.1). The data of `ψ` are transported to the parameters of
`χ`, and `standardInductionCompositeCanonicalRationalScalar_eq_of_parabolicComposition`
identifies the two canonical scalars.
-/

noncomputable section

universe u uG uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviScalarAdmissibleProof

open Aubert.General Induction UnramifiedOperatorFamily StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation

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

/-- Borel structure on a subgroup, as in the constructions of the standard integrals. -/
local instance scalarAdmissibleSubgroupMeasurable {H : Type u} [Group H] [TopologicalSpace H]
    (U : Subgroup H) : MeasurableSpace U := borel _
local instance scalarAdmissibleSubgroupBorel {H : Type u} [Group H] [TopologicalSpace H]
    (U : Subgroup H) : BorelSpace U := ⟨rfl⟩
/-- Borel structure on a quotient `(U ∩ V) \ V`. -/
local instance scalarAdmissibleQuotientMeasurable {H : Type u} [Group H] [TopologicalSpace H]
    (U V : Subgroup H) : MeasurableSpace (QuotientSpace (U := U) V) := borel _
local instance scalarAdmissibleQuotientBorel {H : Type u} [Group H] [TopologicalSpace H]
    (U V : Subgroup H) : BorelSpace (QuotientSpace (U := U) V) := ⟨rfl⟩

section Triple

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- **Distance additivity through an opposite endpoint.** If `ψ₂ = ψ₀⁻¹`, then
`d(P₂, P₀) = d(P₂, P₁) + d(P₁, P₀)` for every `ψ₁`: the radicals of `ψ₀` and `ψ₀⁻¹` meet
trivially, and so do their opposites. -/
theorem isDistanceAdditive_of_inverse (ψ₀ ψ₁ ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hinv : Dynamic.inverseCocharacter ψ₀ = ψ₂) : IsDistanceAdditive ψ₀ ψ₁ ψ₂ := by
  subst hinv
  have he : radical ψ₀ ⊓ radical (Dynamic.inverseCocharacter ψ₀) = ⊥ :=
    radical_inf_oppositeRadical ψ₀
  have hrev := radical_inf_oppositeRadical (Dynamic.inverseCocharacter ψ₀)
  constructor
  · rw [he]
    exact bot_le
  · change radical (Dynamic.inverseCocharacter ψ₀) ⊓
      oppositeRadical (Dynamic.inverseCocharacter ψ₀) ≤ _
    rw [hrev]
    exact bot_le

variable [Smooth G.X.hom]

/-- **IV.1 (12) on an open set, for a triple `(ψ₀, ψ₁, ψ₀⁻¹)`.** On every open nonempty set `D`
of unramified parameters inside the domains `Ω₁₀`, `Ω₂₁` of two restricted standard integrals
and inside the full domain of `J_{P₂|P₀}`, the composite `J_{P₂|P₁} J_{P₁|P₀}` is `J_{P₂|P₀}`.
This is the hypothesis `HasOpenInductionComposition` of the canonical-scalar comparison. -/
theorem hasOpenInductionComposition_of_triple (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (ψ₀ ψ₁ ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ)
    (h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ)
    (hinv : Dynamic.inverseCocharacter ψ₀ = ψ₂)
    (hK₁₀ : CommonLeviSplitting.SplitsAlong K ψ₀ ψ₁)
    (hK₂₁ : CommonLeviSplitting.SplitsAlong K ψ₁ ψ₂)
    (hδ₁₀ : SquaredModulusCompatibility (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
      (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁))
    (hδ₂₁ : SquaredModulusCompatibility (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁)
      (commonDecomposition χ ψ₂ h₂) (radical_isClosed ψ₂))
    (hδ₂₀ : SquaredModulusCompatibility (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
      (commonDecomposition χ ψ₂ h₂) (radical_isClosed ψ₂))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    {Ω₁₀ Ω₂₁ : Set (unramifiedCharacters (normCharacters χ))}
    (hΩ₁₀ : Ω₁₀ ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₁ A)
    (hΩ₂₁ : Ω₂₁ ⊆ pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A)
    {D : Set (unramifiedCharacters (normCharacters χ))} (hD : IsOpen D) (hne : D.Nonempty)
    (hD₁₀ : D ⊆ Ω₁₀) (hD₂₁ : D ⊆ Ω₂₁)
    (hD₂₀ : D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₂ A) :
    HasOpenInductionComposition (parameterScheme χ)
      (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
      (commonDecomposition χ ψ₁ h₁) (radical_isClosed ψ₁)
      (commonDecomposition χ ψ₂ h₂) (radical_isClosed ψ₂)
      (parameterHomeomorph χ) A
      (fun z => pairFamily χ K hK ψ₀ h₀ ψ₁ h₁ hδ₁₀ A ⟨z.val, hΩ₁₀ z.property⟩)
      (fun z => pairFamily χ K hK ψ₁ h₁ ψ₂ h₂ hδ₂₁ A ⟨z.val, hΩ₂₁ z.property⟩)
      (pairFamily χ K hK ψ₀ h₀ ψ₂ h₂ hδ₂₀ A) := by
  refine ⟨D, hD, hne, hD₁₀, hD₂₁, hD₂₀, fun z hz => ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  exact conditionalDynamicCommonLeviComposition distanceAdditiveRadicalFactorization hG χ K hK
    ψ₀ ψ₁ ψ₂ h₀ h₁ h₂ (isDistanceAdditive_of_inverse ψ₀ ψ₁ ψ₂ hinv) hK₁₀ hK₂₁ hδ₁₀ hδ₂₁ hδ₂₀ A z
    (hΩ₁₀ (hD₁₀ hz)) (hΩ₂₁ (hD₂₁ hz)) (hD₂₀ hz) f

end Triple

/-! ### Continuation data read back along a parameter isomorphism -/

section InverseTransport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L L' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine L.X.left] [IsAffine L'.X.left]

attribute [local instance] pairScalarPointTopology

set_option hygiene false in
local notation "XL" => unramifiedCharacters (fun φ => (rationalNormCharacters L φ).toMul)
set_option hygiene false in
local notation "XL'" => unramifiedCharacters (fun φ => (rationalNormCharacters L' φ).toMul)

/-- The preimage of a nonempty set under `z ↦ z ∘ iso⁻¹` is nonempty. -/
theorem transport_preimage_nonempty (iso : L ≅ L') {D' : Set XL'} (h : D'.Nonempty) :
    (rationalUnramifiedCharacterTransport iso ⁻¹' D').Nonempty := by
  obtain ⟨z', hz'⟩ := h
  refine ⟨rationalUnramifiedCharacterRestrict iso.hom z', ?_⟩
  change rationalUnramifiedCharacterRestrict iso.inv
    (rationalUnramifiedCharacterRestrict iso.hom z') ∈ D'
  rwa [← rationalUnramifiedCharacterRestrict_comp, Iso.inv_hom_id,
    rationalUnramifiedCharacterRestrict_id]

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P₀ P₁ M U₀ U₁ : Subgroup G}
  (h₀ : IsSemidirectDecomposition P₀ M U₀) (hU₀ : IsClosed (U₀ : Set G))
  (hδ₀ : IsUnimodularModulus U₀ hU₀)
  (h₁ : IsSemidirectDecomposition P₁ M U₁) (hU₁ : IsClosed (U₁ : Set G))
  (hδ₁ : IsUnimodularModulus U₁ hU₁)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hP₀ : IsClosed (P₀ : Set G)) (hP₁ : IsClosed (P₁ : Set G))
  (hP₀K : ∀ g : G, ∃ p : P₀, ∃ k : K, g = (p : G) * (k : G))
  (hP₁K : ∀ g : G, ∃ p : P₁, ∃ k : K, g = (p : G) * (k : G))
  (hr₀ : Continuous h₀.projection) (hr₁ : Continuous h₁.projection)
  (e : GroupScheme.rationalPoints L ≃ₜ* M)
  (hν : ∀ φ, Continuous (rationalNormCharacters L φ).toMul)
  (e' : GroupScheme.rationalPoints L' ≃ₜ* M)
  (hν' : ∀ φ, Continuous (rationalNormCharacters L' φ).toMul)
  (A : SmoothRep.{0, uG, uV} ℂ M)
  [MeasurableSpace (QuotientSpace (U := U₀) U₁)]
  (q₁₀ : Measure (QuotientSpace (U := U₀) U₁))

set_option hygiene false in
local notation "νL" => (fun φ => (rationalNormCharacters L φ).toMul)
set_option hygiene false in
local notation "νL'" => (fun φ => (rationalNormCharacters L' φ).toMul)
set_option hygiene false in
local notation "νM" =>
  (fun φ => (rationalNormCharacters L φ).toMul.comp e.symm.toMulEquiv.toMonoidHom)
set_option hygiene false in
local notation "νM'" =>
  (fun φ => (rationalNormCharacters L' φ).toMul.comp e'.symm.toMulEquiv.toMonoidHom)
set_option hygiene false in
local notation "hνM" => (fun φ => (hν φ).comp e.symm.continuous)
set_option hygiene false in
local notation "hνM'" => (fun φ => (hν' φ).comp e'.symm.continuous)
set_option hygiene false in
local notation "Rinv" => rationalUnramifiedCharacterTransport iso

/-- **Full domains along `z ↦ z ∘ iso⁻¹`.** If `z` lies in the full domain of the standard
integral computed through `e`, then `z ∘ iso⁻¹` lies in the full domain computed through `e'`. -/
theorem transport_mem_fullDomainRegion (iso : L ≅ L')
    (he : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = e y) {z : XL}
    (hz : z ∈ standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e νL q₁₀ A) :
    Rinv z ∈ standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e' νL' q₁₀ A := by
  rw [standardIntertwiningFullDomainRegion_restrict_iff h₀ hU₀ e e' A q₁₀ iso he,
    rationalUnramifiedCharacterRestrict_transport]
  exact hz

/-- **Subsets of full domains along `z ↦ z ∘ iso⁻¹`.** The preimage of a subset of the full
domain computed through `e'` lies in the full domain computed through `e`. -/
theorem transport_preimage_subset (iso : L ≅ L')
    (he : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = e y) {D' : Set XL'}
    (hD' : D' ⊆ standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e' νL' q₁₀ A) :
    Rinv ⁻¹' D' ⊆ standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e νL q₁₀ A := by
  intro z hz
  have h := (standardIntertwiningFullDomainRegion_restrict_iff h₀ hU₀ e e' A q₁₀ iso he
    (Rinv z)).mp (hD' hz)
  rwa [rationalUnramifiedCharacterRestrict_transport] at h

/-- **Irreducibility along `z ↦ z ∘ iso⁻¹`.** Irreducibility of the normalized inductions
computed through `e'` on `D'` gives irreducibility of those computed through `e` on the
preimage of `D'`. -/
theorem transport_isIrreducible (iso : L ≅ L')
    (he : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = e y) {D' : Set XL'}
    (hi' : ∀ z ∈ D', (UnramifiedLeviInduction h₀ hU₀ νM'
      (unramifiedCharactersHomeomorph e' νL' z) A).IsIrreducible) :
    ∀ z ∈ Rinv ⁻¹' D', (UnramifiedLeviInduction h₀ hU₀ νM
      (unramifiedCharactersHomeomorph e νL z) A).IsIrreducible := by
  intro z hz
  have h := hi' (Rinv z) hz
  rwa [unramifiedLeviInduction_congr h₀ hU₀ A _ _
    (unramifiedCharactersHomeomorph_restrict iso e e' he _),
    rationalUnramifiedCharacterRestrict_transport] at h

variable [T2Space G]
  [MeasurableSpace U₁] [BorelSpace U₁]
  [MeasurableSpace (U₀.subgroupOf U₁)] [BorelSpace (U₀.subgroupOf U₁)]
  [BorelSpace (QuotientSpace (U := U₀) U₁)]
  (μU₁ : Measure U₁) (μI₁₀ : Measure (U₀.subgroupOf U₁))
  [IsHaarMeasure μU₁] [μU₁.Regular] [IsMulRightInvariant μU₁]
  [IsHaarMeasure μI₁₀] [μI₁₀.Regular] [IsMulRightInvariant μI₁₀]
  (hq₁₀ : QuotientIntegration.IsCompatible (U₀.subgroupOf U₁) μU₁ μI₁₀ q₁₀)
  (hM : IsClosed (M : Set G))
  (hsq₁₀ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)

/-- The compact picture of the standard integral at a point of its full domain depends only on
the underlying unramified parameter. -/
theorem compactStandardFamily_congr
    (z z' : standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e νL q₁₀ A) (h : z.val = z'.val) :
    compactIntertwiningOperator h₀ hU₀ hδ₀ K hP₀ hK hP₀K νM hνM hr₀
        h₁ hU₁ hδ₁ hP₁ hP₁K hr₁ (unramifiedCharactersHomeomorph e νL z.val) A
        (standardInductionIntertwinerFamily h₀ hU₀ U₁ e νL q₁₀ h₁ hU₁
          μU₁ μI₁₀ hq₁₀ hM hsq₁₀ A z) =
      compactIntertwiningOperator h₀ hU₀ hδ₀ K hP₀ hK hP₀K νM hνM hr₀
        h₁ hU₁ hδ₁ hP₁ hP₁K hr₁ (unramifiedCharactersHomeomorph e νL z'.val) A
        (standardInductionIntertwinerFamily h₀ hU₀ U₁ e νL q₁₀ h₁ hU₁
          μU₁ μI₁₀ hq₁₀ hM hsq₁₀ A z') := by
  obtain ⟨w, hw⟩ := z
  obtain ⟨w', hw'⟩ := z'
  obtain rfl : w = w' := h
  rfl

/-- **Continuation data read back along `iso`.** Let `iso : L ≅ L'` be compatible with the
identifications `e : L(F) ≃ M` and `e' : L'(F) ≃ M`. Continuation data of the compact standard
integrals computed through `e'`, on their full domain, give continuation data of those computed
through `e`: denominator and numerators are precomposed with `z ↦ z ∘ iso⁻¹`. -/
def inverseTransportContinuation (iso : L ≅ L')
    (he : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = e y)
    (p' : RationalOperatorContinuationData
      (standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e' νL' q₁₀ A)
      (fun z => compactIntertwiningOperator h₀ hU₀ hδ₀ K hP₀ hK hP₀K νM' hνM' hr₀
        h₁ hU₁ hδ₁ hP₁ hP₁K hr₁ (unramifiedCharactersHomeomorph e' νL' z.val) A
        (standardInductionIntertwinerFamily h₀ hU₀ U₁ e' νL' q₁₀ h₁ hU₁
          μU₁ μI₁₀ hq₁₀ hM hsq₁₀ A z))) :
    RationalOperatorContinuationData
      (standardIntertwiningFullDomainRegion h₀ hU₀ U₁ e νL q₁₀ A)
      (fun z => compactIntertwiningOperator h₀ hU₀ hδ₀ K hP₀ hK hP₀K νM hνM hr₀
        h₁ hU₁ hδ₁ hP₁ hP₁K hr₁ (unramifiedCharactersHomeomorph e νL z.val) A
        (standardInductionIntertwinerFamily h₀ hU₀ U₁ e νL q₁₀ h₁ hU₁
          μU₁ μI₁₀ hq₁₀ hM hsq₁₀ A z)) :=
  continuationRestrict iso.inv p'
    (fun _ hz => transport_mem_fullDomainRegion h₀ hU₀ e e' A q₁₀ iso he hz)
    (fun z => (compactStandardFamily_congr h₀ hU₀ hδ₀ h₁ hU₁ hδ₁ K hK hP₀ hP₁ hP₀K hP₁K hr₀ hr₁
        e hν A q₁₀ μU₁ μI₁₀ hq₁₀ hM hsq₁₀ z
        ⟨rationalUnramifiedCharacterRestrict iso.hom (Rinv z.val), by
          rw [rationalUnramifiedCharacterRestrict_transport]
          exact z.property⟩
        (rationalUnramifiedCharacterRestrict_transport iso z.val).symm).trans
      (standardInductionIntertwinerFamily_compact_restrict h₀ hU₀ hδ₀ h₁ hU₁ hδ₁ K hK
        hP₀ hP₁ hP₀K hP₁K hr₀ hr₁ e hν e' hν' A q₁₀ μU₁ μI₁₀ hq₁₀ hM hsq₁₀ iso he
        ⟨Rinv z.val, transport_mem_fullDomainRegion h₀ hU₀ e e' A q₁₀ iso he z.property⟩).symm)

end InverseTransport

/-! ### The comparison for two cocharacters with the same centralizer -/

section Dynamic

attribute [local instance] pairScalarPointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

set_option hygiene false in
local notation "νL'" => (fun φ => (rationalNormCharacters L' φ).toMul)
set_option hygiene false in
local notation "νM'" =>
  (fun φ => (rationalNormCharacters L' φ).toMul.comp e'.symm.toMulEquiv.toMonoidHom)
set_option hygiene false in
local notation "hνM'" => (fun φ => (hν' φ).comp e'.symm.continuous)

/-- **IV.3 (1) on the parameters of `χ`.** The canonical data of the pair `(P(ψ), P(ψ⁻¹))` are
stated over an arbitrary parameter group scheme `L'` with an isomorphism `iso` from the
parameter scheme of `χ`, and over an arbitrary subgroup `M'` equal to the Levi
`M = Z_G(χ)(F)`, through an identification `e'` of `L'(F)` with `M'` compatible with `iso`.
After substituting `M' = M`, the canonical scalar of `(P(ψ), P(ψ⁻¹))` is transported to the
parameters of `χ` and compared with the canonical scalar of `(P(χ), P(χ⁻¹))` through the eight
composition identities `J_{P''|P'} J_{P'|P} = J_{P''|P}` on open sets. -/
private theorem scalarAdmissible_transport
    (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (hM : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (hs : CommonLeviSplitting.IsCommonLeviSplitting K χ ψ)
    (hPK : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic χ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic χ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hPK' : ∀ x : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hOppK' : ∀ x : RationalPoint F G.X,
      ∃ p : oppositeParabolic ψ, ∃ k : K,
        x = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
    (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (q : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DForward DReverse : Set (unramifiedCharacters (normCharacters χ))}
    (hDForward : IsOpen DForward) (hneForward : DForward.Nonempty)
    (hDForwardΩ : DForward ⊆ forwardFullDomainRegion χ K hK A)
    (hDReverse : IsOpen DReverse) (hneReverse : DReverse.Nonempty)
    (hDReverseΩ : DReverse ⊆ reverseFullDomainRegion χ K hK A)
    {D : Set (unramifiedCharacters (normCharacters χ))} (hD : IsOpen D) (hne : D.Nonempty)
    (hi : ∀ z ∈ D,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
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
    (A' : SmoothRep.{0, u, uV} ℂ M') (hA' : A' = SmoothRep.pullback f.symm A)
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
    (hMeq : M' = levi χ) :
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
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi) := by
  subst M'
  obtain rfl : f = ContinuousMulEquiv.refl (levi χ) :=
    ContinuousMulEquiv.ext fun m => Subtype.ext (hf m)
  have hA : A' = A := hA'.trans (pairScalar_pullback_refl A)
  subst A'
  have hχi : Dynamic.centralizer (Dynamic.inverseCocharacter χ) = Dynamic.centralizer χ :=
    Dynamic.centralizer_inverseCocharacter χ
  have hψi : Dynamic.centralizer (Dynamic.inverseCocharacter ψ) = Dynamic.centralizer χ :=
    centralizer_inverseCocharacter_eq χ ψ hM
  -- The squared-modulus identities of the eight cross integrals (IV.1.1).
  obtain ⟨δ₁₀, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    χ rfl hPK ψ hM hPK' A hadm hfin
  obtain ⟨δ₀₂, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    (Dynamic.inverseCocharacter ψ) hψi hOppK' χ rfl hPK A hadm hfin
  obtain ⟨δ₂₃, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    (Dynamic.inverseCocharacter χ) hχi hOppK (Dynamic.inverseCocharacter ψ) hψi hOppK'
    A hadm hfin
  obtain ⟨δ₃₁, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    ψ hM hPK' (Dynamic.inverseCocharacter χ) hχi hOppK A hadm hfin
  obtain ⟨δ₀₁, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    ψ hM hPK' χ rfl hPK A hadm hfin
  obtain ⟨δ₁₃, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    (Dynamic.inverseCocharacter χ) hχi hOppK ψ hM hPK' A hadm hfin
  obtain ⟨δ₃₂, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    (Dynamic.inverseCocharacter ψ) hψi hOppK' (Dynamic.inverseCocharacter χ) hχi hOppK
    A hadm hfin
  obtain ⟨δ₂₀, -⟩ := conditionalDynamicCommonLeviContinuation F G hG χ K hK
    χ rfl hPK (Dynamic.inverseCocharacter ψ) hψi hOppK' A hadm hfin
  -- Open sets inside the three full domains of each of the eight triples.
  obtain ⟨D₁, hD₁, hne₁, hD₁a, hD₁b, hD₁c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      (Dynamic.inverseCocharacter ψ) hψi χ rfl ψ hM
      (Dynamic.inverseCocharacter_inverseCocharacter ψ) hOppK' hPK hadm hfin
  obtain ⟨D₂, hD₂, hne₂, hD₂a, hD₂b, hD₂c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      ψ hM (Dynamic.inverseCocharacter χ) hχi (Dynamic.inverseCocharacter ψ) hψi
      rfl hPK' hOppK hadm hfin
  obtain ⟨D₃, hD₃, hne₃, hD₃a, hD₃b, hD₃c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      (Dynamic.inverseCocharacter χ) hχi (Dynamic.inverseCocharacter ψ) hψi χ rfl
      (Dynamic.inverseCocharacter_inverseCocharacter χ) hOppK hOppK' hadm hfin
  obtain ⟨D₄, hD₄, hne₄, hD₄a, hD₄b, hD₄c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      χ rfl ψ hM (Dynamic.inverseCocharacter χ) hχi rfl hPK hPK' hadm hfin
  obtain ⟨D₅, hD₅, hne₅, hD₅a, hD₅b, hD₅c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      (Dynamic.inverseCocharacter χ) hχi ψ hM χ rfl
      (Dynamic.inverseCocharacter_inverseCocharacter χ) hOppK hPK' hadm hfin
  obtain ⟨D₆, hD₆, hne₆, hD₆a, hD₆b, hD₆c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      χ rfl (Dynamic.inverseCocharacter ψ) hψi (Dynamic.inverseCocharacter χ) hχi
      rfl hPK hOppK' hadm hfin
  obtain ⟨D₇, hD₇, hne₇, hD₇a, hD₇b, hD₇c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      (Dynamic.inverseCocharacter ψ) hψi (Dynamic.inverseCocharacter χ) hχi ψ hM
      (Dynamic.inverseCocharacter_inverseCocharacter ψ) hOppK' hOppK hadm hfin
  obtain ⟨D₈, hD₈, hne₈, hD₈a, hD₈b, hD₈c⟩ :=
    ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion χ hG K hK A
      ψ hM χ rfl (Dynamic.inverseCocharacter ψ) hψi rfl hPK' hPK hadm hfin
  -- The regions of the eight cross integrals: each is the union of the two triple sets in
  -- which it occurs.
  have hΩ₁₀ := Set.union_subset hD₁b hD₄a
  have hΩ₀₂ := Set.union_subset hD₁a hD₃b
  have hΩ₂₃ := Set.union_subset hD₂b hD₃a
  have hΩ₃₁ := Set.union_subset hD₂a hD₄b
  have hΩ₀₁ := Set.union_subset hD₅b hD₈a
  have hΩ₁₃ := Set.union_subset hD₅a hD₇b
  have hΩ₃₂ := Set.union_subset hD₆b hD₇a
  have hΩ₂₀ := Set.union_subset hD₆a hD₈b
  -- Continuation data of the eight cross integrals on these regions.
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  have cont : ∀ (b : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      (hb : Dynamic.centralizer b = Dynamic.centralizer χ)
      (hbK : ∀ g : RationalPoint F G.X, ∃ p : parabolic b, ∃ k : K,
        g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
      (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      (hc : Dynamic.centralizer c = Dynamic.centralizer χ)
      (hcK : ∀ g : RationalPoint F G.X, ∃ p : parabolic c, ∃ k : K,
        g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
      (hδ : SquaredModulusCompatibility (commonDecomposition χ b hb) (radical_isClosed b)
        (commonDecomposition χ c hc) (radical_isClosed c))
      {Ω : Set (unramifiedCharacters (normCharacters χ))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
      (hsub : Ω ⊆ pairFullDomainRegion χ K hK b hb c A),
      Nonempty (PairContinuation χ hG K hK b hb hbK c hc hcK hδ A Ω hsub) :=
    fun b hb hbK c hc hcK hδ _ hΩ hne hsub =>
      ⟨rationalOperatorContinuation (parameterScheme χ) (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) hΩ hne subset_rfl _
        (pairCompactRationalOn_of_isOpen_subset hG χ b c hb hc a ha K hK hbK hcK hδ A
          hadm hfin hsub hΩ)⟩
  obtain ⟨p₁₀⟩ := cont χ rfl hPK ψ hM hPK' δ₁₀ (hD₁.union hD₄)
    (hne₁.mono Set.subset_union_left) hΩ₁₀
  obtain ⟨p₀₂⟩ := cont (Dynamic.inverseCocharacter ψ) hψi hOppK' χ rfl hPK δ₀₂
    (hD₁.union hD₃) (hne₁.mono Set.subset_union_left) hΩ₀₂
  obtain ⟨p₂₃⟩ := cont (Dynamic.inverseCocharacter χ) hχi hOppK
    (Dynamic.inverseCocharacter ψ) hψi hOppK' δ₂₃
    (hD₂.union hD₃) (hne₂.mono Set.subset_union_left) hΩ₂₃
  obtain ⟨p₃₁⟩ := cont ψ hM hPK' (Dynamic.inverseCocharacter χ) hχi hOppK δ₃₁
    (hD₂.union hD₄) (hne₂.mono Set.subset_union_left) hΩ₃₁
  obtain ⟨p₀₁⟩ := cont ψ hM hPK' χ rfl hPK δ₀₁ (hD₅.union hD₈)
    (hne₅.mono Set.subset_union_left) hΩ₀₁
  obtain ⟨p₁₃⟩ := cont (Dynamic.inverseCocharacter χ) hχi hOppK ψ hM hPK' δ₁₃
    (hD₅.union hD₇) (hne₅.mono Set.subset_union_left) hΩ₁₃
  obtain ⟨p₃₂⟩ := cont (Dynamic.inverseCocharacter ψ) hψi hOppK'
    (Dynamic.inverseCocharacter χ) hχi hOppK δ₃₂
    (hD₆.union hD₇) (hne₆.mono Set.subset_union_left) hΩ₃₂
  obtain ⟨p₂₀⟩ := cont χ rfl hPK (Dynamic.inverseCocharacter ψ) hψi hOppK' δ₂₀
    (hD₆.union hD₈) (hne₆.mono Set.subset_union_left) hΩ₂₀
  -- The eight composition identities `J_{P''|P'} J_{P'|P} = J_{P''|P}` (IV.1 (12)).
  have c₁₂ := hasOpenInductionComposition_of_triple hG χ K hK
    (Dynamic.inverseCocharacter ψ) χ ψ hψi rfl hM
    (Dynamic.inverseCocharacter_inverseCocharacter ψ) hs.right.inverse hs.left
    δ₀₂ δ₁₀ hsq₀₁' A hΩ₀₂ hΩ₁₀ hD₁ hne₁ Set.subset_union_left Set.subset_union_left hD₁c
  have c₂₁ := hasOpenInductionComposition_of_triple hG χ K hK
    ψ (Dynamic.inverseCocharacter χ) (Dynamic.inverseCocharacter ψ) hM hχi hψi
    rfl hs.right_inverse hs.left_inverse.inverse
    δ₃₁ δ₂₃ hsq₁₀' A hΩ₃₁ hΩ₂₃ hD₂ hne₂ Set.subset_union_left Set.subset_union_left hD₂c
  have c₀₃ := hasOpenInductionComposition_of_triple hG χ K hK
    (Dynamic.inverseCocharacter χ) (Dynamic.inverseCocharacter ψ) χ hχi hψi rfl
    (Dynamic.inverseCocharacter_inverseCocharacter χ) hs.left_inverse.inverse hs.right.inverse
    δ₂₃ δ₀₂ (conditionalReverseSquaredModulus χ hRefl hCST hG) A hΩ₂₃ hΩ₀₂ hD₃ hne₃
    Set.subset_union_right Set.subset_union_right hD₃c
  have c₃₀ := hasOpenInductionComposition_of_triple hG χ K hK
    χ ψ (Dynamic.inverseCocharacter χ) rfl hM hχi
    rfl hs.left hs.right_inverse
    δ₁₀ δ₃₁ (conditionalSquaredModulus χ hRefl hCST hG) A hΩ₁₀ hΩ₃₁ hD₄ hne₄
    Set.subset_union_right Set.subset_union_right hD₄c
  have c₀₃' := hasOpenInductionComposition_of_triple hG χ K hK
    (Dynamic.inverseCocharacter χ) ψ χ hχi hM rfl
    (Dynamic.inverseCocharacter_inverseCocharacter χ) hs.left.inverse hs.right
    δ₁₃ δ₀₁ (conditionalReverseSquaredModulus χ hRefl hCST hG) A hΩ₁₃ hΩ₀₁ hD₅ hne₅
    Set.subset_union_left Set.subset_union_left hD₅c
  have c₃₀' := hasOpenInductionComposition_of_triple hG χ K hK
    χ (Dynamic.inverseCocharacter ψ) (Dynamic.inverseCocharacter χ) rfl hψi hχi
    rfl hs.left_inverse hs.right_inverse.inverse
    δ₂₀ δ₃₂ (conditionalSquaredModulus χ hRefl hCST hG) A hΩ₂₀ hΩ₃₂ hD₆ hne₆
    Set.subset_union_left Set.subset_union_left hD₆c
  have c₁₂' := hasOpenInductionComposition_of_triple hG χ K hK
    (Dynamic.inverseCocharacter ψ) (Dynamic.inverseCocharacter χ) ψ hψi hχi hM
    (Dynamic.inverseCocharacter_inverseCocharacter ψ) hs.right_inverse.inverse hs.left.inverse
    δ₃₂ δ₁₃ hsq₀₁' A hΩ₃₂ hΩ₁₃ hD₇ hne₇ Set.subset_union_right Set.subset_union_right hD₇c
  have c₂₁' := hasOpenInductionComposition_of_triple hG χ K hK
    ψ χ (Dynamic.inverseCocharacter ψ) hM rfl hψi
    rfl hs.right hs.left_inverse
    δ₀₁ δ₂₀ hsq₁₀' A hΩ₀₁ hΩ₂₀ hD₈ hne₈ Set.subset_union_right Set.subset_union_right hD₈c
  -- The data of `ψ` read back on the parameters of `χ`.
  have he'' : ∀ y, e' (GroupScheme.rationalPoints.map iso.hom y) = parameterHomeomorph χ y :=
    fun y => (he' y).trans (ContinuousMulEquiv.refl_apply (levi χ) _)
  let pT := inverseTransportContinuation h₀' (radical_isClosed ψ) (radical_unimodular ψ hG)
    h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG) K hK
    (parabolic_isClosed ψ) (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁'
    (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' A
    (forwardQuotientMeasure ψ K hK) (oppositeRadicalHaar ψ K hK)
    (forwardIntersectionHaar ψ K hK) (forwardQuotientMeasure_isCompatible ψ K hK) hM' hsq₁₀'
    iso he'' p'
  let qT := inverseTransportContinuation h₁' (oppositeRadical_isClosed ψ)
    (oppositeRadical_unimodular ψ hG) h₀' (radical_isClosed ψ) (radical_unimodular ψ hG) K hK
    (oppositeParabolic_isClosed ψ) (parabolic_isClosed ψ) hOppK' hPK' hr₁' hr₀'
    (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' A
    (reverseQuotientMeasure ψ K hK) (radicalHaar ψ K hK)
    (reverseIntersectionHaar ψ K hK) (reverseQuotientMeasure_isCompatible ψ K hK) hM' hsq₀₁'
    iso he'' q'
  have hRinv := map_continuous (rationalUnramifiedCharacterTransport iso)
  have hDT₁₀ := hDForward'.preimage hRinv
  have hneT₁₀ := transport_preimage_nonempty iso hneForward'
  have hDT₁₀Ω := transport_preimage_subset h₀' (radical_isClosed ψ) (parameterHomeomorph χ) e' A
    (forwardQuotientMeasure ψ K hK) iso he'' hDForwardΩ'
  have hDT₀₁ := hDReverse'.preimage hRinv
  have hneT₀₁ := transport_preimage_nonempty iso hneReverse'
  have hDT₀₁Ω := transport_preimage_subset h₁' (oppositeRadical_isClosed ψ)
    (parameterHomeomorph χ) e' A (reverseQuotientMeasure ψ K hK) iso he'' hDReverseΩ'
  have hDT := hD'.preimage hRinv
  have hneT := transport_preimage_nonempty iso hne'
  have hiT := transport_isIrreducible h₀' (radical_isClosed ψ) (parameterHomeomorph χ) e' A
    iso he'' hi'
  refine (standardInductionCompositeCanonicalRationalScalar_transport
    (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
    hp' hL' h₀' (radical_isClosed ψ) (radical_unimodular ψ hG)
    h₁' (oppositeRadical_isClosed ψ) (oppositeRadical_unimodular ψ hG)
    K hK (parabolic_isClosed ψ) (oppositeParabolic_isClosed ψ) hPK' hOppK' hr₀' hr₁'
    (parameterHomeomorph χ) (normCharacters_continuous χ) e' hν' A
    (forwardQuotientMeasure ψ K hK) (reverseQuotientMeasure ψ K hK)
    (radicalHaar ψ K hK) (oppositeRadicalHaar ψ K hK)
    (forwardIntersectionHaar ψ K hK) (reverseIntersectionHaar ψ K hK)
    (forwardQuotientMeasure_isCompatible ψ K hK) (reverseQuotientMeasure_isCompatible ψ K hK)
    hM' hsq₁₀' hsq₀₁' iso he'' pT qT hneT₁₀ hDT₁₀Ω hneT₀₁ hDT₀₁Ω hneT hiT
    p' q' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ'
    hD' hne' hi').trans
    (congrArg (rationalUnramifiedFunctionFieldEquiv _ _ _ _ iso) ?_)
  exact standardInductionCompositeCanonicalRationalScalar_eq_of_parabolicComposition
    (L := parameterScheme χ) (hp := parameterProjection_continuous χ)
    (hL := parameterScheme_isConnectedReductive χ hG)
    (h₀ := decomposition χ) (hU₀ := radical_isClosed χ) (hδ₀ := radical_unimodular χ hG)
    (h₁ := h₀') (hU₁ := radical_isClosed ψ) (hδ₁ := radical_unimodular ψ hG)
    (h₂ := h₁') (hU₂ := oppositeRadical_isClosed ψ) (hδ₂ := oppositeRadical_unimodular ψ hG)
    (h₃ := oppositeDecomposition χ) (hU₃ := oppositeRadical_isClosed χ)
    (hδ₃ := oppositeRadical_unimodular χ hG) (K := K) (hK := hK)
    (hP₀ := parabolic_isClosed χ) (hP₁ := parabolic_isClosed ψ)
    (hP₂ := oppositeParabolic_isClosed ψ) (hP₃ := oppositeParabolic_isClosed χ)
    (hP₀K := hPK) (hP₁K := hPK') (hP₂K := hOppK') (hP₃K := hOppK)
    (hr₀ := projection_continuous χ) (hr₁ := hr₀') (hr₂ := hr₁')
    (hr₃ := oppositeProjection_continuous χ)
    (e := parameterHomeomorph χ) (hν := normCharacters_continuous χ) (A := A)
    (q₃₀ := forwardQuotientMeasure χ K hK) (q₀₃ := reverseQuotientMeasure χ K hK)
    (q₂₁ := forwardQuotientMeasure ψ K hK) (q₁₂ := reverseQuotientMeasure ψ K hK)
    (μU₀ := radicalHaar χ K hK) (μU₁ := radicalHaar ψ K hK)
    (μU₂ := oppositeRadicalHaar ψ K hK) (μU₃ := oppositeRadicalHaar χ K hK)
    (μI₃₀ := forwardIntersectionHaar χ K hK) (μI₀₃ := reverseIntersectionHaar χ K hK)
    (μI₂₁ := forwardIntersectionHaar ψ K hK) (μI₁₂ := reverseIntersectionHaar ψ K hK)
    (hq₃₀ := forwardQuotientMeasure_isCompatible χ K hK)
    (hq₀₃ := reverseQuotientMeasure_isCompatible χ K hK)
    (hq₂₁ := forwardQuotientMeasure_isCompatible ψ K hK)
    (hq₁₂ := reverseQuotientMeasure_isCompatible ψ K hK) (hM := hM')
    (hsq₃₀ := conditionalSquaredModulus χ hRefl hCST hG)
    (hsq₀₃ := conditionalReverseSquaredModulus χ hRefl hCST hG)
    (hsq₂₁ := hsq₁₀') (hsq₁₂ := hsq₀₁')
    (p₃₀ := p) (p₀₃ := q) (p₂₁ := pT) (p₁₂ := qT)
    (hD₃₀ := hDForward) (hne₃₀ := hneForward) (hD₃₀Ω := hDForwardΩ)
    (hD₀₃ := hDReverse) (hne₀₃ := hneReverse) (hD₀₃Ω := hDReverseΩ)
    (hD₂₁ := hDT₁₀) (hne₂₁ := hneT₁₀) (hD₂₁Ω := hDT₁₀Ω)
    (hD₁₂ := hDT₀₁) (hne₁₂ := hneT₀₁) (hD₁₂Ω := hDT₀₁Ω)
    (hD := hD) (hne := hne) (hi := hi) (hD' := hDT) (hne' := hneT) (hi' := hiT)
    (J₁₀ := fun z => pairFamily χ K hK χ rfl ψ hM δ₁₀ A ⟨z.val, hΩ₁₀ z.property⟩)
    (J₀₂ := fun z => pairFamily χ K hK (Dynamic.inverseCocharacter ψ) hψi χ rfl δ₀₂ A
      ⟨z.val, hΩ₀₂ z.property⟩)
    (J₂₃ := fun z => pairFamily χ K hK (Dynamic.inverseCocharacter χ) hχi
      (Dynamic.inverseCocharacter ψ) hψi δ₂₃ A ⟨z.val, hΩ₂₃ z.property⟩)
    (J₃₁ := fun z => pairFamily χ K hK ψ hM (Dynamic.inverseCocharacter χ) hχi δ₃₁ A
      ⟨z.val, hΩ₃₁ z.property⟩)
    (J₀₁ := fun z => pairFamily χ K hK ψ hM χ rfl δ₀₁ A ⟨z.val, hΩ₀₁ z.property⟩)
    (J₁₃ := fun z => pairFamily χ K hK (Dynamic.inverseCocharacter χ) hχi ψ hM δ₁₃ A
      ⟨z.val, hΩ₁₃ z.property⟩)
    (J₃₂ := fun z => pairFamily χ K hK (Dynamic.inverseCocharacter ψ) hψi
      (Dynamic.inverseCocharacter χ) hχi δ₃₂ A ⟨z.val, hΩ₃₂ z.property⟩)
    (J₂₀ := fun z => pairFamily χ K hK χ rfl (Dynamic.inverseCocharacter ψ) hψi δ₂₀ A
      ⟨z.val, hΩ₂₀ z.property⟩)
    (p₁₀ := p₁₀) (p₀₂ := p₀₂) (p₂₃ := p₂₃) (p₃₁ := p₃₁)
    (p₀₁ := p₀₁) (p₁₃ := p₁₃) (p₃₂ := p₃₂) (p₂₀ := p₂₀)
    (h₁₂ := c₁₂) (h₂₁ := c₂₁) (h₀₃ := c₀₃) (h₃₀ := c₃₀)
    (h₀₃' := c₀₃') (h₃₀' := c₃₀') (h₁₂' := c₁₂') (h₂₁' := c₂₁')

/-- **Waldspurger IV.3 (1) for admissible inducing representations of finite length.** For two
cocharacters `χ`, `ψ` with the same centralizer `M`, the canonical scalar of `(P(ψ), P(ψ⁻¹))`
is the transport along `parameterChangeIso χ ψ hM` of the canonical scalar of `(P(χ), P(χ⁻¹))`,
for every admissible representation of finite length of `M(F)`. -/
theorem _root_.Langlands.Plancherel.conditionalDynamicCommonLeviScalarAdmissible :
    ConditionalDynamicCommonLeviScalarAdmissibleStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ _ χ ψ hRefl hCST hG hM K hK hs hPK hOppK hPK' hOppK' A hadm hfin p q
    DForward DReverse hDForward hneForward hDForwardΩ hDReverse hneReverse hDReverseΩ D hD hne hi
    p' q' DForward' DReverse' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse'
    hDReverseΩ' D' hD' hne' hi'
  exact scalarAdmissible_transport χ ψ hRefl hCST hG hM
    K hK hs hPK hOppK hPK' hOppK' A hadm hfin p q hDForward hneForward hDForwardΩ
    hDReverse hneReverse hDReverseΩ hD hne hi
    (parameterProjection_continuous ψ) (parameterScheme_isConnectedReductive ψ hG)
    (parameterChangeIso χ ψ hM)
    (decomposition ψ) (oppositeDecomposition ψ) (projection_continuous ψ)
    (oppositeProjection_continuous ψ) (levi_isClosed ψ)
    (conditionalSquaredModulus ψ hRefl hCST hG) (conditionalReverseSquaredModulus ψ hRefl hCST hG)
    (parameterHomeomorph ψ) (normCharacters_continuous ψ)
    (leviChange χ ψ hM) (leviChange_apply_coe χ ψ hM)
    (parameterHomeomorph_parameterChangeIso χ ψ hM) (changeRepresentation χ ψ hM A) rfl
    p' q' hDForward' hneForward' hDForwardΩ' hDReverse' hneReverse' hDReverseΩ' hD' hne' hi'
    (Subgroup.ext (changeLevi_mem_iff χ ψ hM))

end Dynamic

end Langlands.Plancherel.DynamicCommonLeviScalarAdmissibleProof
