import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakJacquetBranch
import Langlands.Representation.Plancherel.ActualCommonLeviV3GenericPreservation
import Langlands.Representation.Plancherel.CoefficientTensorInjectivity
import Langlands.Representation.Plancherel.DynamicOppositeUniformNonvanishing

/-! # The compact evaluations of a regular weak branch -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uP

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.RationalDynamicSource

open Aubert.General Induction CompactInduction StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicOppositeContinuedTests DynamicCommonLeviComposition DynamicCommonLeviCompact
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviV3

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
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.parabolicLocallyCompact
  ActualCommonLeviV3.radicalLocallyCompact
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
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : ∀ g : rationalPoints G, ∃ p : parabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (z : unramifiedCharacters (normCharacters χ))

set_option hygiene false in
local notation "B" => twistObject χ z A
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
local notation "I" => normalizedInductionFunctor d hU
set_option hygiene false in
local notation "L" => normalizedInductionLeviEquiv d hU hδ B
set_option hygiene false in
local notation "Ldual" => normalizedInductionLeviEquiv d hU hδ (B).contragredient
set_option hygiene false in
local notation "Kvec" => compactEquiv χ hG K hK χ rfl hPK z A
set_option hygiene false in
local notation "Kdual" => dualCompactEquiv χ hG K hK χ rfl hPK A z

section Chart

variable (hB : (B).IsAdmissible) (π : SmoothRep.{0, u, uP} ℂ (rationalPoints G))
  (E : π.representation.Equiv ((I).obj B).representation)

set_option hygiene false in
local notation "C" => compactCellDualChart χ hG K hK hPK B hB π E

/-- The two compact restrictions of the coefficient transported by an
ambient equivalence. The dual restriction includes the inverse twist. -/
def compactCellCoefficientPicture : CoefficientTensor π ≃ₗ[ℂ] compactFiber χ K χ rfl A :=
  TensorProduct.congr (E.toLinearEquiv.trans ((L).toLinearEquiv.trans Kvec))
    ((C).toLinearEquiv.trans ((Ldual).toLinearEquiv.trans Kdual))

set_option hygiene false in
local notation "Cpic" => compactCellCoefficientPicture χ hG K hK hPK A z hB π E
set_option hygiene false in
local notation "Ct" => compactTensorEquiv χ hG K hK χ rfl hPK A z
set_option hygiene false in
local notation "T" => tensorEquiv χ hG K hK χ rfl hPK A z

set_option maxHeartbeats 3200000 in
/-- The compact tensor built from the ambient equivalence represents the
same ambient coefficient with the fixed compact Haar probability. -/
theorem compactCellCoefficientPicture_coefficient
    (w : CoefficientTensor π) :
    leviCoefficientMap d hU B K hδ hK (parabolic_isClosed χ) (projection_continuous χ)
      (iwasawa_sets K χ hPK) (ambient_modularCharacter hG) (common_modularCharacter χ hG χ rfl)
      hB ((Ct).symm (Cpic w)) = coefficientTensorMap π w := by
  let := quotientCompact K hK χ hPK
  let Em := leviCoefficientTensorEquiv d hU B K hδ hK (parabolic_isClosed χ)
    (projection_continuous χ) (iwasawa_sets K χ hPK) (ambient_modularCharacter hG)
    (common_modularCharacter χ hG χ rfl) hB
  have heq : Em.toLinearEquiv.toLinearMap.comp ((Ct).symm.toLinearMap.comp (Cpic).toLinearMap) =
      (coefficientTensorCongr E).toLinearMap := by
    apply TensorProduct.ext'
    intro v ℓ
    let f := L (E v)
    let l := Ldual (C ℓ)
    have ht := compactTensorEquiv_tmul χ hG K hK χ rfl hPK A z f l
    have hc : (Ct).symm (Cpic (v ⊗ₜ[ℂ] ℓ)) = T (f ⊗ₜ[ℂ] l) := by
      apply (Ct).injective
      rw [LinearEquiv.apply_symm_apply, ht]
      exact TensorProduct.congr_tmul _ _ _ _
    change Em ((Ct).symm (Cpic (v ⊗ₜ[ℂ] ℓ))) = coefficientTensorCongr E (v ⊗ₜ[ℂ] ℓ)
    rw [hc, coefficientTensorCongr_tmul]
    have ht' := leviCoefficientTensorEquiv_tmul d hU B K hδ hK (parabolic_isClosed χ)
      (projection_continuous χ) (iwasawa_sets K χ hPK) (ambient_modularCharacter hG)
      (common_modularCharacter χ hG χ rfl) hB f l
    refine ht'.trans ?_
    simp only [f, l, leviInducedSmoothDualEquiv, Representation.Equiv.trans_apply,
      Representation.Equiv.symm_apply_apply, compactCellDualChart]
    exact congrArg (fun x => E v ⊗ₜ[ℂ] x)
      ((CompactInduction.integralDualEquiv d hU (parabolic_isClosed χ) (projection_continuous χ) K hK
        (iwasawa_sets K χ hPK) (ambient_modularCharacter hG) (common_modularCharacter χ hG χ rfl)
        B hB).symm_apply_apply (smoothContragredientEquiv E.symm ℓ))
  change coefficientTensorMap ((I).obj B) (Em ((Ct).symm (Cpic w))) = _
  rw [show Em ((Ct).symm (Cpic w)) = coefficientTensorCongr E w from LinearMap.congr_fun heq w]
  exact coefficientTensorMap_congr E w

set_option maxHeartbeats 3200000 in
/-- The ambient coefficient determines the compact tensor when the
normalized induction on the branch is irreducible. -/
theorem compactCellCoefficientPicture_eq_of_coefficient
    (hirr : ((I).obj B).IsIrreducible) (w : CoefficientTensor π) (v : compactFiber χ K χ rfl A)
    (hv : leviCoefficientMap d hU B K hδ hK (parabolic_isClosed χ) (projection_continuous χ)
      (iwasawa_sets K χ hPK) (ambient_modularCharacter hG) (common_modularCharacter χ hG χ rfl)
      hB ((Ct).symm v) = coefficientTensorMap π w) :
    v = Cpic w := by
  let := quotientCompact K hK χ hPK
  have hI : ((I).obj B).IsAdmissible :=
    normalizedInductionFunctor_obj_isAdmissible d hU (projection_continuous χ) B hB
  let Em := leviCoefficientTensorEquiv d hU B K hδ hK (parabolic_isClosed χ)
    (projection_continuous χ) (iwasawa_sets K χ hPK) (ambient_modularCharacter hG)
    (common_modularCharacter χ hG χ rfl) hB
  apply (Ct).symm.injective
  apply Em.toLinearEquiv.injective
  apply coefficientTensorMap_injective _ hI hirr
  exact hv.trans (compactCellCoefficientPicture_coefficient χ hG K hK hPK A z hB π E w).symm

end Chart

section Untwist

/-- On the fixed inducing carrier the dual inverse-twist identification
removes the unitary character from the coefficient tensor. -/
def untwistWeakBranchTensor : CoefficientTensor B ≃ₗ[ℂ] CoefficientTensor A :=
  TensorProduct.congr (LinearEquiv.refl ℂ A) (dualTwistEquiv χ z A).toLinearEquiv

set_option maxHeartbeats 2400000 in
/-- The original coefficient differs from the fixed-carrier coefficient by
the character value at the Levi point. -/
theorem coefficientTensorMap_untwistWeakBranchTensor (w : CoefficientTensor B) (m : levi χ) :
    coefficientTensorMap B w m = ((parameterTransport χ z).val m : ℂ) *
      coefficientTensorMap A (untwistWeakBranchTensor χ A z w) m := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v ℓ =>
    change ℓ.val (((parameterTransport χ z).val m : ℂ) • A.representation m v) =
      ((parameterTransport χ z).val m : ℂ) * ((dualTwistEquiv χ z A) ℓ).val (A.representation m v)
    rw [map_smul, smul_eq_mul]
    rfl
  | add v w hv hw => simp only [map_add, LocallyConstant.add_apply, hv, hw, mul_add]

end Untwist

section Evaluation

variable (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hOppK : ∀ g : rationalPoints G, ∃ p : oppositeParabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
  {D : Set (unramifiedCharacters (normCharacters χ))}
  (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ forwardFullDomainRegion χ K hK A.contragredient)
  (hz : z⁻¹ ∈ p.regularRegion)

set_option hygiene false in
local notation "Ddual" => dualTwistEquiv χ z A
set_option hygiene false in
local notation "J" => forwardIntertwiner χ hRefl hCST hG K hK hPK hOppK
  A.contragredient p hD hne hDΩ ⟨z⁻¹, hz⟩

include hD hne hDΩ in
set_option maxHeartbeats 4200000 in
/-- Dual evaluation after the opposite continuation is evaluation on the
compact picture after its continued operator. Both sides use the same
underlying functional on the inducing carrier. -/
theorem compactCellContinuedDualValue_compact (ℓ : (I).obj (B).contragredient) :
    Ddual (compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A
      p hD hne hDΩ z hz ℓ) =
      (compactPictureEvalOne d' K A.contragredient)
        (p.continuedOperator ⟨z⁻¹, hz⟩ (Kdual (Ldual ℓ))) := by
  let Eq := compactEquiv χ hG K hK (Dynamic.inverseCocharacter χ)
    (Dynamic.centralizer_inverseCocharacter χ) hOppK z⁻¹ A.contragredient
  let Ep := compactEquiv χ hG K hK χ rfl hPK z⁻¹ A.contragredient
  let Eℓ := dualInductionEquiv χ hG χ rfl A z (Ldual ℓ)
  have h := continuedInductionIntertwiner_compact
    (parameterScheme χ) (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) d hU hδ d' hU'
    (oppositeRadical_unimodular χ hG) K hK (parabolic_isClosed χ) (oppositeParabolic_isClosed χ)
    hPK hOppK (projection_continuous χ) (oppositeProjection_continuous χ) (parameterHomeomorph χ)
    (normCharacters_continuous χ) A.contragredient
    (conditionalForwardFamily χ K hK hRefl hCST hG A.contragredient)
    p hD hne hDΩ ⟨z⁻¹, hz⟩
  have he : Eq (J Eℓ) = p.continuedOperator ⟨z⁻¹, hz⟩ (Kdual (Ldual ℓ)) := by
    have h' := LinearMap.congr_fun h (Ep Eℓ)
    change Eq (J (Ep.symm (Ep Eℓ))) = p.continuedOperator ⟨z⁻¹, hz⟩ (Ep Eℓ) at h'
    rw [Ep.symm_apply_apply] at h'
    exact h'
  change Ddual ((Ddual).symm (eval _ _ (J Eℓ) 1)) = _
  rw [Representation.Equiv.apply_symm_apply]
  exact congrArg (compactPictureEvalOne d' K A.contragredient) he

variable (hB : (B).IsAdmissible) (π : SmoothRep.{0, u, uP} ℂ (rationalPoints G))
  (E : π.representation.Equiv ((I).obj B).representation)

set_option hygiene false in
local notation "C" => compactCellDualChart χ hG K hK hPK B hB π E
set_option hygiene false in
local notation "Cpic" => compactCellCoefficientPicture χ hG K hK hPK A z hB π E
set_option hygiene false in
local notation "ev" => compactPictureEvalOne d K A
set_option hygiene false in
local notation "ev'" => compactPictureEvalOne d' K A.contragredient
set_option hygiene false in
local notation "P" => p.continuedOperator ⟨z⁻¹, hz⟩

set_option maxHeartbeats 3200000 in
/-- The two Jacquet evaluations on a transported ambient coefficient tensor
are the ordinary and continued dual compact evaluations on its two factors. -/
theorem compactCellCoefficientPicture_eval
    (f : π →ₗ[ℂ] B) (l : SmoothDual π.representation →ₗ[ℂ] SmoothDual (B).representation)
    (hf : ∀ v, f v = eval (parabolic χ) (inducingRepresentation d hU B) (E v) 1)
    (hl : ∀ w, l w =
      compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz (C w))
    (w : CoefficientTensor π) :
    TensorProduct.map ev ((ev').comp P) (Cpic w) =
      untwistWeakBranchTensor χ A z (TensorProduct.map f l w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul v w =>
    change (ev (Kvec (L (E v))) ⊗ₜ[ℂ] ev' (P (Kdual (Ldual (C w))))) =
      f v ⊗ₜ[ℂ] Ddual (l w)
    rw [hf v, hl w, compactCellContinuedDualValue_compact χ hG K hK hPK A z
      hRefl hCST hOppK p hD hne hDΩ hz]
    rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]; rfl

end Evaluation


end Langlands.Plancherel.RationalDynamicSource
