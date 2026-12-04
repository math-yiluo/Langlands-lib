import Langlands.Representation.Plancherel.DynamicOppositeContragredientDomain
import Langlands.Representation.Plancherel.DynamicOppositeDualAdjunctionProof
import Langlands.Representation.Plancherel.DynamicCommonLeviCompact

/-! # Duality for the round trip of two opposite parabolics with a common Levi -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviPairDual

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact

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
local instance pairDualLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance pairDualLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance pairDualLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance pairDualLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance pairDualRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance pairDualRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance pairDualRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance pairDualRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance pairDualIntersectionMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance pairDualIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance pairDualQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance pairDualQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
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

/-- **Haar reciprocity for two opposite radicals with a common Levi.** If `U(ψ') = U(ψ)⁻` as
subgroups of `G(F)` and `ψ`, `ψ'` have the centralizer `M` of `χ`, the restrictions to
`M(F)` of the modular characters of `U(ψ)` and `U(ψ')` are mutually inverse. -/
theorem pairHaarReciprocity
    (hRefl : RelativeRootReflectionExistenceStatement.{u})
    (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
    (hrad : radical ψ' = oppositeRadical ψ) (m : levi χ) :
    HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
        (h₀).levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
        (h₁).levi_le_normalizer m = 1 :=
  (mul_comm _ _).trans
    (RationalPointFamily.dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus
      hRefl hCST hG ψ (radical ψ') (levi χ) (radical ψ) hrad
      (by rw [hψ]) rfl
      (radical_isClosed ψ') (radical_isClosed ψ) (h₁).levi_le_normalizer
      (h₀).levi_le_normalizer m)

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
/-- **Duality adjunction for a common-Levi pair** (Waldspurger IV.1 (11)). If `K` is stable
under the two Levi projections, the compact integral from `P(ψ)` to `P(ψ')` on `A ⊗ z` and the
compact integral back on the smooth contragredient `Ǎ ⊗ z⁻¹` are adjoint for the compact
duality pairing. -/
theorem compactFamily_dualAdjunction
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (hz : z.val⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
    (φ : CompactInductionPicture (h₀) K A)
    (φ' : CompactInductionPicture (h₁) K A.contragredient) :
    compactPictureDualPairing (h₁) K hK A
        (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z φ) φ' =
      compactPictureDualPairing (h₀) K hK A φ
        (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient
          ⟨z.val⁻¹, hz⟩ φ') := by
  have hMr : (subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (levi_modularCharacter_eq_one χ hG) _
  exact compactPicture_dualAdjunction (h₀) (radical_isClosed ψ)
    (radical_unimodular ψ hG) K (parabolic_isClosed ψ) hK hψK (leviNormCharacters χ) hνχ
    (commonProjection_continuous χ ψ hψ) (h₁) (radical_isClosed ψ')
    (radical_unimodular ψ' hG) (parabolic_isClosed ψ') hψ'K
    (commonProjection_continuous χ ψ' hψ') hbot hKsplit hK'split hrec
    (μM := subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ))
    (subgroupCompactOpenHaar_mass K hK _ _)
    (μU := radicalHaar ψ K hK) (subgroupCompactOpenHaar_mass K hK _ _)
    (μU' := radicalHaar ψ' K hK) (subgroupCompactOpenHaar_mass K hK _ _)
    (μI := pairIntersectionHaar K hK ψ ψ') (sourceIntersectionHaar_univ K hK _ _ _ _ hbot)
    (μI' := pairIntersectionHaar K hK ψ' ψ)
    (sourceIntersectionHaar_univ K hK _ _ _ _ ((inf_comm _ _).trans hbot))
    (pairQuotientMeasure_isCompatible K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ' ψ)
    (parameterTransport χ z.val) (parameterTransport χ z.val⁻¹)
    (parameterTransport_mul_inv χ z.val)
    (pairFamily χ K hK ψ hψ ψ' hψ' hδ A z)
    (pairFamily χ K hK ψ' hψ' ψ hψ hδ' A.contragredient ⟨z.val⁻¹, hz⟩)
    (pairFamily_spec χ K hK ψ hψ ψ' hψ' hδ A z)
    (pairFamily_spec χ K hK ψ' hψ' ψ hψ hδ' A.contragredient ⟨z.val⁻¹, hz⟩) φ φ'

include hG hψK hψ'K hbot hrec hδ' in
/-- For an admissible `A` with an invariant positive definite form, the conjugate inverse of a
parameter of the full domain from `P(ψ)` to `P(ψ')` lies in the full domain back. -/
theorem conjInv_mem_pairFullDomainRegion
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    {z : unramifiedCharacters (normCharacters χ)}
    (hz : z ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A) :
    unramifiedConjInv (normCharacters χ) z ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A := by
  have hMr : (subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (levi_modularCharacter_eq_one χ hG) _
  exact domain_eq_top_of_forward (h₀) (radical_isClosed ψ) (h₁) (radical_isClosed ψ') b
    (χ₁ := (parameterTransport χ z).val.toMonoidHom)
    (χ₂ := (parameterTransport χ (unramifiedConjInv (normCharacters χ) z)).val.toMonoidHom)
    (hχ₁ := unramifiedCharacter_isOpen_ker _ _) (hχ₂ := unramifiedCharacter_isOpen_ker _ _)
    hbot K hK hψK hψ'K (parabolic_isClosed ψ) (parabolic_isClosed ψ')
    (commonProjection_continuous χ ψ hψ) (commonProjection_continuous χ ψ' hψ') hrec
    (conj_parameterTransport_mul_conjInv χ z)
    (compactOpenCofinal_of_nonarchimedean (levi χ)) hA
    (μM := subgroupCompactOpenHaar K hK (levi χ) (levi_isClosed χ))
    (μU := radicalHaar ψ K hK) (μU' := radicalHaar ψ' K hK)
    (μI := pairIntersectionHaar K hK ψ ψ') (sourceIntersectionHaar_univ K hK _ _ _ _ hbot)
    (μI' := pairIntersectionHaar K hK ψ' ψ)
    (sourceIntersectionHaar_univ K hK _ _ _ _ ((inf_comm _ _).trans hbot))
    (pairQuotientMeasure_isCompatible K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ' ψ)
    («μ» := RankinSelberg.normalizedCompactOpenHaar K hK)
    (levi_isClosed χ) hδ' hz

include hG hψK hψ'K hbot hrec hδ' in
/-- For an admissible `A` with an invariant positive definite form, inversion carries the full
domain from `P(ψ)` to `P(ψ')` for `A` into the full domain back for the smooth contragredient. -/
theorem inv_mem_pairFullDomainRegion_contragredient
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    {z : unramifiedCharacters (normCharacters χ)}
    (hz : z ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A) :
    z⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient :=
  domain_twist_eq_top_of_conjEquiv (h₁) (radical_isClosed ψ') (radical ψ)
    (pairQuotientMeasure K hK ψ' ψ)
    (conjEquivSmoothContragredient (compactOpenCofinal_of_nonarchimedean (levi χ)) b hA) _ _
    (parameterTransport_inv_eq_conj_conjInv χ z)
    (conjInv_mem_pairFullDomainRegion χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot hrec hδ' A hA b hz)

set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "hpχ" => parameterProjection_continuous χ
set_option hygiene false in
local notation "hLχ" => parameterScheme_isConnectedReductive χ hG

include hbot hrec in
/-- **The round trip on the smooth contragredient.** Let `A` be admissible with an invariant
positive definite form and let `K` be stable under the two Levi projections. Let `p`, `q`
continue the compact integrals from `P(ψ)` to `P(ψ')` and back on `A`, and `p'`, `q'` the same
integrals on `Ǎ`. For compact vectors `v` of `A` and `v'` of `Ǎ` and a constant `c`, the
fraction extracted from `q' ∘ p'` by `v'` and `c ⟨v, ·⟩` is the fraction extracted from
`q ∘ p` by `v` and `c ⟨·, v'⟩`, composed with inversion of the parameter. -/
theorem continuedCompositeRationalScalar_pair_contragredient
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' A)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A))
    (q : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ A)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A))
    (p' : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A.contragredient))
    (q' : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient))
    {D E : Set (unramifiedCharacters (normCharacters χ))}
    (hD : IsOpen D) (hneD : D.Nonempty) (hDΩ : D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (hE : IsOpen E) (hneE : E.Nonempty) (hEΛ : E ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ A)
    (hΩ' : (pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient).Nonempty)
    (hΛ' : (pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient).Nonempty)
    (v : CompactInductionPicture (h₀) K A) (v' : CompactInductionPicture (h₀) K A.contragredient)
    (c : ℂ) :
    continuedCompositeRationalScalar Lχ hpχ hLχ p' q' hΩ' hΛ' v'
        (c • compactPictureDualBilin (h₀) K hK A v) =
      rationalUnramifiedFunctionFieldInversion Lχ hpχ hLχ
        (continuedCompositeRationalScalar Lχ hpχ hLχ p q (hneD.mono hDΩ) (hneE.mono hEΛ) v
          (c • (compactPictureDualBilin (h₀) K hK A).flip v')) := by
  have hinvD : ∀ w ∈ D, w⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient :=
    fun w hw => inv_mem_pairFullDomainRegion_contragredient χ hG K hK ψ hψ hψK ψ' hψ' hψ'K
      hbot hrec hδ' A hA b (hDΩ hw)
  have hinvE : ∀ w ∈ E, w⁻¹ ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A.contragredient :=
    fun w hw => inv_mem_pairFullDomainRegion_contragredient χ hG K hK ψ' hψ' hψ'K ψ hψ hψK
      ((inf_comm _ _).trans hbot) (fun m => (mul_comm _ _).trans (hrec m)) hδ A hA b (hEΛ hw)
  exact continuedCompositeRationalScalar_dual Lχ hpχ hLχ
    (compactPictureDualBilin (h₀) K hK A) (compactPictureDualBilin (h₁) K hK A) p q p' q'
    hD hneD hDΩ hinvD
    (fun w hw u u' => compactFamily_dualAdjunction χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot hrec
      hδ hδ' hKsplit hK'split A ⟨w, hDΩ hw⟩ (hinvD w hw) u u')
    hE hneE hEΛ hinvE
    (fun w hw u u' => compactFamily_dualAdjunction χ hG K hK ψ' hψ' hψ'K ψ hψ hψK
      ((inf_comm _ _).trans hbot) (fun m => (mul_comm _ _).trans (hrec m)) hδ' hδ
      hK'split hKsplit A ⟨w, hEΛ hw⟩ (hinvE w hw) u u')
    (hneD.mono hDΩ) (hneE.mono hEΛ) hΩ' hΛ' v v' c
    (c • (compactPictureDualBilin (h₀) K hK A).flip v')
    (c • compactPictureDualBilin (h₀) K hK A v) (fun _ => rfl) (fun _ => rfl)

end Langlands.Plancherel.DynamicCommonLeviPairDual
