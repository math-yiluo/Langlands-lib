import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakCasselmanCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellContinuedTest
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DynamicInducedOrbitWavePacket
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Plancherel.ActualCommonLeviV3GenericPreservation
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient

/-! # Jacquet maps of a regular common-Levi branch -/

noncomputable section

universe u uV uP

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Plancherel.RationalDynamicSource

open Aubert.General Induction Haar Jacquet StandardIntertwining UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction DynamicOppositeHermitianAdjunctionProof
open ActualCommonLeviTensor DynamicOppositeContinuedTests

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
  sourceGlobalPointMeasurable sourceGlobalPointBorel
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace6
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace6

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

local instance branchParabolicLocallyCompact : LocallyCompactSpace (parabolic χ) :=
  (parabolic_isClosed χ).locallyCompactSpace

local instance branchLeviLocallyCompact : LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace

local instance branchRadicalLocallyCompact : LocallyCompactSpace (radical χ) :=
  (radical_isClosed χ).locallyCompactSpace

local instance branchRadicalSecondCountable : SecondCountableTopology (radical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical χ : Set (RationalPoint F G.X))

local instance branchOppositeRadicalSecondCountable : SecondCountableTopology (oppositeRadical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (oppositeRadical χ : Set (RationalPoint F G.X))

variable (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "d" => decomposition χ
set_option hygiene false in
local notation "d'" => oppositeDecomposition χ
set_option hygiene false in
local notation "hU" => radical_isClosed χ
set_option hygiene false in
local notation "hU'" => oppositeRadical_isClosed χ
set_option hygiene false in
local notation "hδ" => radical_unimodular χ hG
set_option hygiene false in
local notation "hδ'" => oppositeRadical_unimodular χ hG
set_option hygiene false in
local notation "I" => normalizedInductionFunctor d hU
set_option hygiene false in
local notation "I'" => normalizedInductionFunctor d' hU'

section CompactDuality

variable (B : SmoothRep.{0, u, uV} ℂ (levi χ)) (hB : B.IsAdmissible)
  (π : SmoothRep.{0, u, uP} ℂ Γ)
  (E : π.representation.Equiv ((I).obj B).representation)

set_option hygiene false in
local notation "D_K" => CompactInduction.integralDualEquiv d hU
  (parabolic_isClosed χ) (projection_continuous χ) K hK (ActualCommonLeviV3.iwasawa_sets K χ hPK)
  (ActualCommonLeviV3.ambient_modularCharacter hG)
  (ActualCommonLeviV3.common_modularCharacter χ hG χ rfl) B hB

/-- The probability-normalized compact dual chart of an ambient induction
isomorphism. -/
def compactCellDualChart :
    π.contragredient.representation.Equiv ((I).obj B.contragredient).representation :=
  (smoothContragredientEquiv E.symm).trans D_K

/-- Transport along the ambient equivalence preserves the smooth matrix
coefficient when the dual chart is taken with the same probability Haar. -/
theorem compactCellInducedCoefficient_dualChart (v : π) (ℓ : π.contragredient) (g : Γ) :
    compactCellInducedCoefficient χ K hK B (E v)
        (compactCellDualChart χ hG K hK hPK B hB π E ℓ) g =
      smoothDualPairing π.representation ℓ (π.representation g v) := by
  unfold compactCellInducedCoefficient
  rw [← integral_subtype_comap K.isOpen.measurableSet]
  have he := CompactInduction.integralDualEquiv_pairing d hU
    (parabolic_isClosed χ) (projection_continuous χ) K hK (ActualCommonLeviV3.iwasawa_sets K χ hPK)
    (ActualCommonLeviV3.ambient_modularCharacter hG)
    (ActualCommonLeviV3.common_modularCharacter χ hG χ rfl) B hB
    (smoothContragredientEquiv E.symm ℓ) (E (π.representation g v))
  have hEg : E (π.representation g v) = ((I).obj B).representation g (E v) :=
    Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g v
  have h2 : E.symm (((I).obj B).representation g (E v)) = π.representation g v := by
    rw [← hEg]
    exact E.symm_apply_apply _
  rw [hEg] at he
  exact he.symm.trans (congrArg ℓ.val h2)

end CompactDuality

section ContinuedDual

variable (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
  {D : Set (unramifiedCharacters (normCharacters χ))}
  (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ forwardFullDomainRegion χ K hK A.contragredient)
  (z : unramifiedCharacters (normCharacters χ)) (hz : z⁻¹ ∈ p.regularRegion)

set_option hygiene false in
local notation "B" => twistObject χ z A
set_option hygiene false in
local notation "J" => forwardIntertwiner χ hRefl hCST hG K hK hPK hOppK
  A.contragredient p hD hne hDΩ ⟨z⁻¹, hz⟩
set_option hygiene false in
local notation "Ddual" => dualTwistEquiv χ z A

include hD hne hDΩ hz

/-- The continued opposite dual operator, in the actual normalized ambient
induction of the smooth dual of the current twist. -/
def compactCellContinuedDualIntertwiner :
    ((I).obj (B).contragredient).representation.IntertwiningMap
      ((I').obj (B).contragredient).representation :=
  ((normalizedInductionLeviEquiv d' hU' hδ' (B).contragredient).symm.toIntertwiningMap.comp
      ((CoefficientConjugation.leviInductionCongr d' hU' hδ' (Ddual).symm).toIntertwiningMap.comp
        J)).comp
    ((dualInductionEquiv χ hG χ rfl A z).toIntertwiningMap.comp
      (normalizedInductionLeviEquiv d hU hδ (B).contragredient).toIntertwiningMap)

/-- Evaluation of the transported operator gives the precise functional used
in the compact-cell calculation. -/
theorem eval_compactCellContinuedDualIntertwiner (ℓ : (I).obj (B).contragredient) :
    eval (oppositeParabolic χ) (inducingRepresentation d' hU' (B).contragredient)
      (compactCellContinuedDualIntertwiner χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz ℓ) 1 =
    compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz ℓ :=
  (normalizedInductionLeviEquiv_symm_eval d' hU' hδ' (B).contragredient _ 1).trans
    (CoefficientConjugation.leviInductionCongr_eval d' hU' hδ' (Ddual).symm _ 1)

end ContinuedDual

include hRefl hCST hG in
private theorem closedInverseHalfCharacter_opposite :
    HaarModulus.closedInverseHalfCharacter (oppositeRadical χ) hU' (levi χ)
      (d').levi_le_normalizer = (inverseHalfCharacter (dynamicParabolicModulus χ))⁻¹ := by
  have he : HaarModulus.closedRestrictCharacter (oppositeRadical χ) hU' (levi χ)
      (d').levi_le_normalizer = (dynamicParabolicModulus χ)⁻¹ := by
    ext m : 1
    have H := RationalPointFamily.dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus
      hRefl hCST hG χ (oppositeRadical χ) (levi χ) (radical χ) rfl rfl rfl
      hU' hU (d').levi_le_normalizer (d).levi_le_normalizer m
    change HaarModulus.closedRestrictCharacter _ _ _ _ m * dynamicParabolicModulus χ m = 1 at H
    exact eq_inv_of_mul_eq_one_left H
  rw [HaarModulus.closedInverseHalfCharacter, he]
  apply MonoidHom.ext
  intro m
  simp [inverseHalfCharacter, complexCharacter, positiveHalfCharacter]

section Branch

variable (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
  {D : Set (unramifiedCharacters (normCharacters χ))}
  (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ forwardFullDomainRegion χ K hK A.contragredient)
  (z : unramifiedCharacters (normCharacters χ)) (hz : z⁻¹ ∈ p.regularRegion)

set_option hygiene false in
local notation "B" => twistObject χ z A
set_option hygiene false in
local notation "T" => compactCellContinuedDualIntertwiner χ hRefl hCST hG K hK hPK hOppK
  A p hD hne hDΩ z hz

variable (π : SmoothRep.{0, u, uP} ℂ Γ)
  (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
  (E : π.representation.Equiv ((I).obj B).representation) (hB : (B).IsAdmissible)

set_option hygiene false in
local notation "C" => compactCellDualChart χ hG K hK hPK B hB π E
set_option hygiene false in
local notation "R" => normalizedActionOfModulus π.representation (unipotentPoints χ)
  (dynamicLeviPoints χ) (dynamicLeviPoints_le_normalizer_radical χ) (dynamicParabolicModulus χ)
set_option hygiene false in
local notation "L" => characterTwistedAction (smoothContragredient π.representation)
  (unipotentPoints (Dynamic.inverseCocharacter χ)) (dynamicLeviPoints χ)
  (dynamicLeviPoints_le_normalizer_oppositeRadical χ)
  (inverseHalfCharacter (dynamicParabolicModulus χ))⁻¹

include E hB ht
set_option maxHeartbeats 5400000 in
/-- For an ambient equivalence to the branch induction, its ordinary and
dual continued evaluations descend to the actual normalized Jacquet actions.
The dual compact-cell test transports with the same inverse-gamma constant. -/
theorem exists_dynamicWeakJacquetBranch (ℓ₀ : SmoothDual (B).representation) (hℓ₀ : ℓ₀ ≠ 0)
    (ξ : Multiplicative ℤ →* ℂˣ) (hunit : ∀ n, ‖(ξ n : ℂ)‖ = 1)
    (hξ : ∀ n (w : B), (B).representation (dynamicContractingHom χ t n) w = (ξ n : ℂ) • w) :
    ∃ (α : (R).IntertwiningMap (B).representation)
      (β : (L).IntertwiningMap (smoothContragredient (B).representation)),
      α ≠ 0 ∧ β ≠ 0 ∧
      (∀ v : π, α (Jacquet.mk π.representation (unipotentPoints χ) v) =
        eval (parabolic χ) (inducingRepresentation d hU B) (E v) 1) ∧
      (∀ ℓ : SmoothDual π.representation, β (Jacquet.mk (smoothContragredient π.representation)
          (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ) =
        compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz (C ℓ)) ∧
      ∃ ℓ : SmoothDual π.representation, β (Jacquet.mk (smoothContragredient π.representation)
          (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ) ≠ 0 ∧
        ∀ v m, weakPart (dynamicContractingHom χ t)
            (dynamicConstantTerm χ t (fun g => smoothDualPairing π.representation ℓ
              (π.representation g v))) m =
          (gammaReal χ K hK : ℂ)⁻¹ *
            (β (Jacquet.mk (smoothContragredient π.representation)
              (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ)).val
              ((B).representation m (α (Jacquet.mk π.representation (unipotentPoints χ) v))) := by
  let f := FirstAdjointness.equiv d hU hδ π B E.toIntertwiningMap
  let e := normalizedJacquetOrdinaryEquiv (radical χ) (levi χ) hU (d).levi_le_normalizer π
  let α : (R).IntertwiningMap (B).representation := f.comp e.symm.toIntertwiningMap
  have hα (v : π) : α (Jacquet.mk π.representation (unipotentPoints χ) v) =
      eval (parabolic χ) (inducingRepresentation d hU B) (E v) 1 := by
    have h1 : e.symm (Jacquet.mk π.representation (unipotentPoints χ) v) =
        Jacquet.Localization.mk π.representation (radical χ) 1 v := by
      rw [← normalizedJacquetOrdinaryEquiv_mk (radical χ) (levi χ) hU (d).levi_le_normalizer π v]
      exact e.symm_apply_apply _
    change f (e.symm (Jacquet.mk π.representation (unipotentPoints χ) v)) = _
    rw [h1]
    exact FirstAdjointness.equiv_mk d hU hδ π B E.toIntertwiningMap v
  let f' := FirstAdjointness.equiv d' hU' hδ' π.contragredient (B).contragredient
    ((T).comp (C).toIntertwiningMap)
  let e' := normalizedJacquetOrdinaryEquiv (oppositeRadical χ) (levi χ) hU'
    (d').levi_le_normalizer π.contragredient
  have hL : characterTwistedAction π.contragredient.representation (oppositeRadical χ)
      (levi χ) (d').levi_le_normalizer
      (HaarModulus.closedInverseHalfCharacter (oppositeRadical χ) hU' (levi χ)
        (d').levi_le_normalizer) = L := by
    rw [closedInverseHalfCharacter_opposite χ hRefl hCST hG]
    rfl
  let β₀ := f'.comp e'.symm.toIntertwiningMap
  let β : (L).IntertwiningMap (smoothContragredient (B).representation) :=
    { toLinearMap := β₀.toLinearMap
      isIntertwining' := fun m => by
        rw [← hL]
        exact β₀.isIntertwining' m }
  have hβ (ℓ : SmoothDual π.representation) : β (Jacquet.mk (smoothContragredient π.representation)
      (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ) =
      compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz (C ℓ) := by
    have h1 : e'.symm (Jacquet.mk (smoothContragredient π.representation)
        (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ) =
        Jacquet.Localization.mk π.contragredient.representation (oppositeRadical χ) 1 ℓ := by
      exact (congrArg e'.symm (normalizedJacquetOrdinaryEquiv_mk (oppositeRadical χ) (levi χ) hU'
        (d').levi_le_normalizer π.contragredient ℓ).symm).trans (e'.symm_apply_apply _)
    change f' (e'.symm (Jacquet.mk (smoothContragredient π.representation)
      (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓ)) = _
    rw [h1]
    exact (FirstAdjointness.equiv_mk d' hU' hδ' π.contragredient (B).contragredient
      ((T).comp (C).toIntertwiningMap) ℓ).trans
      (eval_compactCellContinuedDualIntertwiner χ hRefl hCST hG K hK hPK hOppK A
        p hD hne hDΩ z hz (C ℓ))
  obtain ⟨ℓ, hℓ, htest⟩ := exists_compactCellContinuedWeakTermTest χ hRefl hCST hG K hK
    hPK hOppK A p hD hne hDΩ z hz hB ℓ₀ hℓ₀ t ht ξ hunit hξ
  obtain ⟨ℓπ, hℓπ⟩ : ∃ ℓπ : SmoothDual π.representation, C ℓπ = ℓ := (C).surjective ℓ
  have hβℓ : β (Jacquet.mk (smoothContragredient π.representation)
      (unipotentPoints (Dynamic.inverseCocharacter χ)) ℓπ) ≠ 0 := by
    rw [hβ, hℓπ]
    exact hℓ
  refine ⟨α, β, ?_, ?_, hα, hβ, ℓπ, hβℓ, fun v m => ?_⟩
  · intro hn
    have hsurj := (normalizedInduction_eval_surjective d hU (projection_continuous χ) B).comp
      E.surjective
    have hzero (w : B) : w = 0 := by
      obtain ⟨v, hv⟩ := hsurj w
      have h0 : (0 : B) = eval (parabolic χ) (inducingRepresentation d hU B) (E v) 1 := by
        rw [← hα v, hn]
        rfl
      exact hv.symm.trans h0.symm
    apply hℓ₀
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    rw [hzero w]
    simp
  · intro hn
    apply hβℓ
    rw [hn]
    rfl
  · have H := compactCellInducedCoefficient_dualChart χ hG K hK hPK B hB π E v ℓπ
    have hfun : (fun g => smoothDualPairing π.representation ℓπ (π.representation g v)) =
        compactCellInducedCoefficient χ K hK B (E v) ℓ := by
      funext g
      rw [← H, hℓπ]
    rw [hfun, hβ, hℓπ]
    refine (congrFun (htest (E v)) m).trans ?_
    exact congrArg (fun w => (gammaReal χ K hK : ℂ)⁻¹ *
      (compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz ℓ).val
        ((B).representation m w)) (hα v).symm

end Branch

end Langlands.Plancherel.RationalDynamicSource
