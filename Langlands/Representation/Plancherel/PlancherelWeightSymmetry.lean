import Langlands.Representation.Plancherel.RationalUnitaryRegularValue
import Langlands.Representation.Plancherel.DynamicOppositeScalarTwist
import Langlands.Representation.Plancherel.DynamicOppositeContragredientDomain
import Langlands.Representation.Plancherel.DynamicOppositeAmbientTwist

/-! # Twist, contragredient and ambient symmetries of the Plancherel weight -/

noncomputable section

set_option maxRecDepth 2048

universe u uV uW

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

/-! ### Values of the inverted function -/

section ValueInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : GroupScheme.IsConnectedReductive G)

local instance plancherelWeightSymmetryPointTopology :
    TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X

set_option hygiene false in
local notation "KG" =>
  rationalUnramifiedFunctionField G (continuous_rationalValuationImageProjection G) hG
set_option hygiene false in
local notation "UG" =>
  unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul)
set_option hygiene false in
local notation "ιG" =>
  rationalUnramifiedFunctionFieldInversion G (continuous_rationalValuationImageProjection G) hG
set_option hygiene false in
local notation "σG" => unramifiedRegularInversion (fun ψ => (rationalNormCharacters G ψ).toMul)

/-- Inversion of the parameter preserves regularity on the unitary characters. -/
theorem RationalFunctionUnitaryRegular.inversion {f : KG}
    (hf : RationalFunctionUnitaryRegular G hG f) :
    RationalFunctionUnitaryRegular G hG (ιG f) := by
  intro z
  obtain ⟨m, n, hn, hfmn⟩ := hf z⁻¹
  refine ⟨σG m, σG n, ?_, ?_⟩
  · rw [unramifiedRegularInversion_apply]
    exact hn
  · rw [hfmn, map_div₀, rationalUnramifiedFunctionFieldInversion_algebraMap,
      rationalUnramifiedFunctionFieldInversion_algebraMap]

/-- **Inversion.** The value of `z ↦ f(z⁻¹)` at `z` is the value of `f` at `z⁻¹`. -/
theorem rationalUnitaryValue_inversion {f : KG}
    (hf : RationalFunctionUnitaryRegular G hG f) (z : UG) :
    rationalUnitaryValue G hG (ιG f) (hf.inversion G hG) z =
      rationalUnitaryValue G hG f hf z⁻¹ := by
  obtain ⟨m, n, hn, hfmn⟩ := hf z⁻¹
  have hn' : (σG n).val (unitaryToUnramified G z) ≠ 0 := by
    rw [unramifiedRegularInversion_apply]
    exact hn
  rw [rationalUnitaryValue_eq G hG hf z⁻¹ hn hfmn,
    rationalUnitaryValue_eq G hG _ z hn'
      (by rw [hfmn, map_div₀, rationalUnramifiedFunctionFieldInversion_algebraMap,
        rationalUnramifiedFunctionFieldInversion_algebraMap]),
    unramifiedRegularInversion_apply, unramifiedRegularInversion_apply]
  rfl

end ValueInversion

/-! ### The Plancherel weight -/

section Weight

open Aubert.General UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalDynamicSource
open RationalPlancherelDensity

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
  (ζ : cocharacterLattice T)

set_option hygiene false in
local notation "χ" => CommGroupScheme.groupHom ζ ≫ i
set_option hygiene false in
local notation "νL" => normCharacters (CommGroupScheme.groupHom ζ ≫ i)
set_option hygiene false in
local notation "MS" => parameterScheme (CommGroupScheme.groupHom ζ ≫ i)
set_option hygiene false in
local notation "UL" => unitaryUnramifiedCharacters
  (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ζ ≫ i)) ψ).toMul)
set_option hygiene false in
local notation "hMS" => parameterScheme_isConnectedReductive (CommGroupScheme.groupHom ζ ≫ i) hG

variable
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))

/-- **Twist.** If `B` is equivalent to the twist of `A` by a unitary unramified character
`τ`, the Plancherel weight of `B` at `w` is the Plancherel weight of `A` at `τ w`, for
independent continuation data on the two sides. -/
theorem plancherelWeight_twist
    {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)} (τ : UL)
    (a : (A.twist (parameterTransport χ (unitaryToUnramified MS τ)).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ)
        (parameterTransport χ (unitaryToUnramified MS τ)))).representation.Equiv
      B.representation)
    (pA : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (qA : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DFA DRA : Set (unramifiedCharacters νL)}
    (hneFA : DFA.Nonempty) (hDFAΩ : DFA ⊆ forwardFullDomainRegion χ K hK A)
    (hneRA : DRA.Nonempty) (hDRAΩ : DRA ⊆ reverseFullDomainRegion χ K hK A)
    {DA : Set (unramifiedCharacters νL)} (hDA : IsOpen DA) (hneA : DA.Nonempty)
    (hiA : ∀ z ∈ DA,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
    (hregA : RationalFunctionUnitaryRegular MS hMS
      (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
        pA qA hneFA hDFAΩ hneRA hDRAΩ hneA hiA)⁻¹)
    (pB : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK B)
    (qB : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK B)
    {DFB DRB : Set (unramifiedCharacters νL)}
    (hDFB : IsOpen DFB) (hneFB : DFB.Nonempty) (hDFBΩ : DFB ⊆ forwardFullDomainRegion χ K hK B)
    (hDRB : IsOpen DRB) (hneRB : DRB.Nonempty) (hDRBΩ : DRB ⊆ reverseFullDomainRegion χ K hK B)
    {DB : Set (unramifiedCharacters νL)} (hneB : DB.Nonempty)
    (hiB : ∀ z ∈ DB,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) B).IsIrreducible)
    (hregB : RationalFunctionUnitaryRegular MS hMS
      (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK B
        pB qB hneFB hDFBΩ hneRB hDRBΩ hneB hiB)⁻¹)
    (w : UL) :
    plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK B pB qB hneFB hDFBΩ hneRB hDRBΩ
        hneB hiB hregB w =
      plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK A pA qA hneFA hDFAΩ hneRA hDRAΩ
        hneA hiA hregA (τ * w) := by
  rw [plancherelWeight_eq, plancherelWeight_eq]
  congr 1
  have hj := DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist χ K hK
    (unitaryToUnramified MS τ) a hRefl hCST hG hPK hOppK pA qA hneFA hDFAΩ hneRA hDRAΩ
    hDA hneA hiA pB qB hDFB hneFB hDFBΩ hDRB hneRB hDRBΩ hneB hiB
  have hinv : (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK B
        pB qB hneFB hDFBΩ hneRB hDRBΩ hneB hiB)⁻¹ =
      rationalUnramifiedFunctionFieldTranslation MS
        (continuous_rationalValuationImageProjection MS) hMS (unitaryToUnramified MS τ)
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          pA qA hneFA hDFAΩ hneRA hDRAΩ hneA hiA)⁻¹ := by
    rw [hj, map_inv₀]
  rw [rationalUnitaryValue_congr MS hMS hinv hregB (hregA.translation MS hMS τ)]
  exact rationalUnitaryValue_translation MS hMS hregA τ w

/-- **Ambient characters.** Translation by the restriction of an ambient unramified
character, when unitary, fixes the Plancherel weight. -/
theorem plancherelWeight_ambient
    (eta : unramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul)) (τ : UL)
    (hτ : unitaryToUnramified MS τ = DynamicOppositeAmbientTwist.restrictedAmbientParameter χ eta)
    {A : SmoothRep.{0, u, uV} ℂ (levi χ)}
    (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (q : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DForward DReverse : Set (unramifiedCharacters νL)}
    (hDForward : IsOpen DForward) (hneForward : DForward.Nonempty)
    (hDForwardΩ : DForward ⊆ forwardFullDomainRegion χ K hK A)
    (hDReverse : IsOpen DReverse) (hneReverse : DReverse.Nonempty)
    (hDReverseΩ : DReverse ⊆ reverseFullDomainRegion χ K hK A)
    {D : Set (unramifiedCharacters νL)} (hne : D.Nonempty)
    (hi : ∀ z ∈ D,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
    (hreg : RationalFunctionUnitaryRegular MS hMS
      (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
        p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi)⁻¹)
    (w : UL) :
    plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK A p q hneForward hDForwardΩ hneReverse
        hDReverseΩ hne hi hreg (τ * w) =
      plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK A p q hneForward hDForwardΩ hneReverse
        hDReverseΩ hne hi hreg w := by
  rw [plancherelWeight_eq, plancherelWeight_eq]
  congr 1
  have hfix := DynamicOppositeAmbientTwist.conditionalCanonicalRationalScalar_ambient_fixed
    χ hG eta K hK A hRefl hCST hPK hOppK p q hDForward hneForward hDForwardΩ hDReverse
    hneReverse hDReverseΩ hne hi
  rw [← hτ] at hfix
  exact rationalUnitaryValue_mul_left_of_translation_eq MS hMS hreg τ
    (by rw [map_inv₀]; exact congrArg Inv.inv hfix) w

/-- **Contragredient.** Let `A` be admissible with an invariant positive definite form and let
`A'` be equivalent, after twisting by a unitary unramified character `τ`, to the smooth
contragredient of `A`. Then the Plancherel weight of `A'` at `τ w` is the Plancherel weight
of `A` at `w⁻¹`. Continuation data for the contragredient enter only through the canonical
scalar; no regularity of its inverse is assumed. -/
theorem plancherelWeight_contragredient_twist
    (hKsplit : ∀ p : parabolic χ, (p : RationalPoint F G.X) ∈ K →
      ((decomposition χ).projection p : RationalPoint F G.X) ∈ K)
    (hOppKsplit : ∀ p : oppositeParabolic χ, (p : RationalPoint F G.X) ∈ K →
      ((oppositeDecomposition χ).projection p : RationalPoint F G.X) ∈ K)
    {A : SmoothRep.{0, u, uV} ℂ (levi χ)} (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A)
    (q : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A)
    {DForward DReverse : Set (unramifiedCharacters νL)}
    (hDForward : IsOpen DForward) (hneForward : DForward.Nonempty)
    (hDForwardΩ : DForward ⊆ forwardFullDomainRegion χ K hK A)
    (hDReverse : IsOpen DReverse) (hneReverse : DReverse.Nonempty)
    (hDReverseΩ : DReverse ⊆ reverseFullDomainRegion χ K hK A)
    {D : Set (unramifiedCharacters νL)} (hD : IsOpen D) (hne : D.Nonempty)
    (hi : ∀ z ∈ D,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A).IsIrreducible)
    (hreg : RationalFunctionUnitaryRegular MS hMS
      (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
        p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi)⁻¹)
    (pc : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
    (qc : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
    {DFc DRc : Set (unramifiedCharacters νL)}
    (hDFc : IsOpen DFc) (hneFc : DFc.Nonempty)
    (hDFcΩ : DFc ⊆ forwardFullDomainRegion χ K hK A.contragredient)
    (hDRc : IsOpen DRc) (hneRc : DRc.Nonempty)
    (hDRcΩ : DRc ⊆ reverseFullDomainRegion χ K hK A.contragredient)
    {Dc : Set (unramifiedCharacters νL)} (hDc : IsOpen Dc) (hnec : Dc.Nonempty)
    (hic : ∀ z ∈ Dc,
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A.contragredient).IsIrreducible)
    {A' : SmoothRep.{0, u, uW} ℂ (levi χ)} (τ : UL)
    (a : (A'.twist (parameterTransport χ (unitaryToUnramified MS τ)).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters χ)
        (parameterTransport χ (unitaryToUnramified MS τ)))).representation.Equiv
      A.contragredient.representation)
    (p' : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A')
    (q' : ReverseContinuation χ hRefl hCST hG K hK hPK hOppK A')
    {DF' DR' : Set (unramifiedCharacters νL)}
    (hneF' : DF'.Nonempty) (hDF'Ω : DF' ⊆ forwardFullDomainRegion χ K hK A')
    (hneR' : DR'.Nonempty) (hDR'Ω : DR' ⊆ reverseFullDomainRegion χ K hK A')
    {D' : Set (unramifiedCharacters νL)} (hD' : IsOpen D') (hne' : D'.Nonempty)
    (hi' : ∀ z ∈ D',
      (UnramifiedLeviInduction (decomposition χ) (radical_isClosed χ)
        (leviNormCharacters χ) (parameterTransport χ z) A').IsIrreducible)
    (hreg' : RationalFunctionUnitaryRegular MS hMS
      (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A'
        p' q' hneF' hDF'Ω hneR' hDR'Ω hne' hi')⁻¹)
    (w : UL) :
    plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK A' p' q' hneF' hDF'Ω hneR' hDR'Ω
        hne' hi' hreg' (τ * w) =
      plancherelWeight i ζ hRefl hCST hG K hK hPK hOppK A p q hneForward hDForwardΩ
        hneReverse hDReverseΩ hne hi hreg w⁻¹ := by
  rw [plancherelWeight_eq, plancherelWeight_eq]
  congr 1
  have h1 := DynamicOppositeScalarTwist.conditionalCanonicalRationalScalar_twist χ K hK
    (unitaryToUnramified MS τ) a hRefl hCST hG hPK hOppK p' q' hneF' hDF'Ω hneR' hDR'Ω
    hD' hne' hi' pc qc hDFc hneFc hDFcΩ hDRc hneRc hDRcΩ hnec hic
  have h2 := DynamicOppositeContragredientDomain.conditionalCanonicalRationalScalar_contragredient
    χ K hK hRefl hCST hG hPK hOppK A hA b hKsplit hOppKsplit p q hDForward hneForward
    hDForwardΩ hDReverse hneReverse hDReverseΩ hD hne hi pc qc hDFc hneFc hDFcΩ hDRc hneRc
    hDRcΩ hDc hnec hic
  have h3 : rationalUnramifiedFunctionFieldTranslation MS
        (continuous_rationalValuationImageProjection MS) hMS (unitaryToUnramified MS τ)
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A'
          p' q' hneF' hDF'Ω hneR' hDR'Ω hne' hi')⁻¹ =
      rationalUnramifiedFunctionFieldInversion MS
        (continuous_rationalValuationImageProjection MS) hMS
        (conditionalCanonicalRationalScalar χ hRefl hCST hG K hK hPK hOppK A
          p q hneForward hDForwardΩ hneReverse hDReverseΩ hne hi)⁻¹ := by
    rw [map_inv₀, map_inv₀, ← h1, h2]
  rw [← rationalUnitaryValue_translation MS hMS hreg' τ w,
    rationalUnitaryValue_congr MS hMS h3 (hreg'.translation MS hMS τ) (hreg.inversion MS hMS)]
  exact rationalUnitaryValue_inversion MS hMS hreg w

end Weight

end Langlands.Plancherel
