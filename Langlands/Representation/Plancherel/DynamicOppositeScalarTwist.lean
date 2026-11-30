import Langlands.Representation.Plancherel.DynamicOppositeCanonicalScalar
import Langlands.Representation.Plancherel.ContinuedIntertwiningScalarBaseChange

/-! # Twist transport of the actual opposite canonical scalar -/

noncomputable section

set_option maxRecDepth 2048

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.DynamicOppositeScalarTwist

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar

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
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace3
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace3
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace4
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace4
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace5
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace5
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarMeasurableSpace6
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarBorelSpace6

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)}
  (τ : unramifiedCharacters (normCharacters χ))
  (a : (A.twist (parameterTransport χ τ).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ)
        (parameterTransport χ τ))).representation.Equiv B.representation)

include a in
/-- The forward full convergence region of `B` is the preimage of the forward full
convergence region of `A` under `z ↦ τ z`. -/
theorem forwardFullDomainRegion_twist_iff (z : unramifiedCharacters (normCharacters χ)) :
    τ * z ∈ forwardFullDomainRegion χ K hK A ↔ z ∈ forwardFullDomainRegion χ K hK B :=
  standardIntertwiningFullDomainRegion_translation_iff (decomposition χ) (radical_isClosed χ)
    (oppositeRadical χ) (parameterHomeomorph χ) (normCharacters χ)
    (forwardQuotientMeasure χ K hK) τ z a

include a in
/-- The reverse full convergence region of `B` is the preimage of the reverse full
convergence region of `A` under `z ↦ τ z`. -/
theorem reverseFullDomainRegion_twist_iff (z : unramifiedCharacters (normCharacters χ)) :
    τ * z ∈ reverseFullDomainRegion χ K hK A ↔ z ∈ reverseFullDomainRegion χ K hK B :=
  standardIntertwiningFullDomainRegion_translation_iff (oppositeDecomposition χ)
    (oppositeRadical_isClosed χ) (radical χ) (parameterHomeomorph χ) (normCharacters χ)
    (reverseQuotientMeasure χ K hK) τ z a

variable (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (pA : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
  (qA : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
  {DFA DRA : Set (unramifiedCharacters (normCharacters χ))}
  (hDFA : IsOpen DFA) (hneFA : DFA.Nonempty)
  (hDFAΩ : DFA ⊆ forwardFullDomainRegion χ K hK A)
  (hDRA : IsOpen DRA) (hneRA : DRA.Nonempty)
  (hDRAΩ : DRA ⊆ reverseFullDomainRegion χ K hK A)
  {DA : Set (unramifiedCharacters (normCharacters χ))}
  (hDA : IsOpen DA) (hneA : DA.Nonempty)
  (hiA : ∀ z ∈ DA,
    (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
      (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
  (pB : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK B)
  (qB : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK B)
  {DFB DRB : Set (unramifiedCharacters (normCharacters χ))}
  (hDFB : IsOpen DFB) (hneFB : DFB.Nonempty)
  (hDFBΩ : DFB ⊆ forwardFullDomainRegion χ K hK B)
  (hDRB : IsOpen DRB) (hneRB : DRB.Nonempty)
  (hDRBΩ : DRB ⊆ reverseFullDomainRegion χ K hK B)
  {DB : Set (unramifiedCharacters (normCharacters χ))}
  (hneB : DB.Nonempty)
  (hiB : ∀ z ∈ DB,
    (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
      (leviNormCharacters χ) (parameterTransport χ z) B).IsIrreducible)

include a hDA hDFB hDRB in
/-- **Twist transport.** If `B` is equivalent to the twist of `A` by the
unramified parameter `τ`, the canonical scalar of `B` is the translate by `τ`
of the canonical scalar of `A`, for independent continuation data, convergence
sets and irreducibility loci on the two sides. -/
theorem conditionalCanonicalRationalScalar_twist :
    conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK B
        pB qB hneFB hDFBΩ hneRB hDRBΩ hneB hiB =
      rationalUnramifiedFunctionFieldTranslation (parameterScheme χ)
        (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG) τ
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          pA qA hneFA hDFAΩ hneRA hDRAΩ hneA hiA) := by
  have hf : DFB ⊆ (unramifiedParameterTranslation (normCharacters χ) τ) ⁻¹'
      forwardFullDomainRegion χ K hK A := fun z hz =>
    (forwardFullDomainRegion_twist_iff χ K hK τ a z).mpr (hDFBΩ hz)
  have hr : DRB ⊆ (unramifiedParameterTranslation (normCharacters χ) τ) ⁻¹'
      reverseFullDomainRegion χ K hK A := fun z hz =>
    (reverseFullDomainRegion_twist_iff χ K hK τ a z).mpr (hDRBΩ hz)
  unfold conditionalCanonicalRationalScalar standardInductionCompositeCanonicalRationalScalar
  exact continuedInductionCompositeRationalScalar_base_independent (parameterScheme χ)
    (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
    (decomposition χ) (radical_isClosed χ) (radical_unimodular χ hG)
    (oppositeDecomposition χ) (oppositeRadical_isClosed χ) (oppositeRadical_unimodular χ hG)
    K hK (parabolic_isClosed χ) (oppositeParabolic_isClosed χ) hPK hOppK
    (projection_continuous χ) (oppositeProjection_continuous χ)
    (parameterHomeomorph χ) (normCharacters_continuous χ) A B τ
    (conditionalForwardFamily χ K hK hRefl hCST hG A)
    (conditionalReverseFamily χ K hK hRefl hCST hG A) pA qA
    (conditionalForwardFamily χ K hK hRefl hCST hG B)
    (conditionalReverseFamily χ K hK hRefl hCST hG B) pB qB
    hDFB hneFB hf hDFBΩ hDRB hneRB hr hDRBΩ a
    (fun z hz f => standardInductionIntertwinerFamily_natural (decomposition χ)
      (radical_isClosed χ) (oppositeRadical χ) (parameterHomeomorph χ) (normCharacters χ)
      (forwardQuotientMeasure χ K hK) (oppositeDecomposition χ) (oppositeRadical_isClosed χ)
      (oppositeRadicalHaar χ K hK) (forwardIntersectionHaar χ K hK)
      (forwardQuotientMeasure_isCompatible χ K hK) (levi_isClosed χ)
      (conditionalSquaredModulus χ hRefl hCST hG) τ z a (hDFBΩ hz) f)
    (fun z hz f => standardInductionIntertwinerFamily_natural (oppositeDecomposition χ)
      (oppositeRadical_isClosed χ) (radical χ) (parameterHomeomorph χ) (normCharacters χ)
      (reverseQuotientMeasure χ K hK) (decomposition χ) (radical_isClosed χ)
      (radicalHaar χ K hK) (reverseIntersectionHaar χ K hK)
      (reverseQuotientMeasure_isCompatible χ K hK) (levi_isClosed χ)
      (conditionalReverseSquaredModulus χ hRefl hCST hG) τ z a (hDRBΩ hz) f)
    hDA hneA hiA _ _
    (compactInductionScalarExtraction (decomposition χ) (radical_isClosed χ)
      (radical_unimodular χ hG) K (parabolic_isClosed χ) hK hPK (leviNormCharacters χ)
      (fun ψ => (normCharacters_continuous χ ψ).comp (parameterHomeomorph χ).symm.continuous)
      (projection_continuous χ) A (parameterTransport χ (Classical.choose hneA))
      (hiA _ (Classical.choose_spec hneA))).property _ _
    (compactInductionScalarExtraction (decomposition χ) (radical_isClosed χ)
      (radical_unimodular χ hG) K (parabolic_isClosed χ) hK hPK (leviNormCharacters χ)
      (fun ψ => (normCharacters_continuous χ ψ).comp (parameterHomeomorph χ).symm.continuous)
      (projection_continuous χ) B (parameterTransport χ (Classical.choose hneB))
      (hiB _ (Classical.choose_spec hneB))).property

end Langlands.Plancherel.DynamicOppositeScalarTwist
