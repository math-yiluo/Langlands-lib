import Langlands.Global.GeneralLinearResidualDatumInitialCoefficient
import Langlands.Global.AdelicIntertwiningImaginaryLineBound
import Langlands.Global.LocalWavePacketMainTermOriginReduction
import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable

/-! # Meromorphic continuation of the compactly averaged Levi coefficients -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K₀" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K₀ (IsIwasawaCompact.isCompact hK)
local notation "M" => StandardParabolicFamily.M (family F N) J
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)
open Langlands.Analysis.Meromorphic
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "res" => StandardParabolicFamily.normOneInducedRestriction (family F N) J (K := K₀)
local notation "X" => ComplexCharacterParameter F P

/-- Compactly averaged coefficient for the original intertwining integral,
including the scale in the datum Gram formula. -/
def leviAverage (φ : AdelicGL F N → ℂ) (i : Fin C.l) (lam : X) : ℂ :=
  let ψ := φ ∘ adelicHomeomorph F N
  let op := (hK).intertwiningOperator hK ((fam).iU J) ((fam).l J) ((fam).iU J)
    (C.c i) (C.ret i) (C.w i).val ψ lam
  (C.scale : ℂ) * ∫ k : K₀, (fam).inducingLeviPairingAt J op ψ k.val ∂dK

/-- A continuation on the full character parameter space, bounded on the
imaginary subspace and agreeing with the integral in a regular chamber. -/
def HasLeviContinuation (φ : AdelicGL F N → ℂ) (i : Fin C.l) (H : X → ℂ) : Prop :=
  (∃ D : Set X, Set.range (imaginaryParameter F P) ⊆ D ∧ IsMeromorphicInCoordinatesOn H D) ∧
  (∃ B : ℝ, ∀ x, ‖H (imaginaryParameter F P x)‖ ≤ B) ∧
  ∃ R : ℝ, ∀ lam : X, ((fam).rootPresentation J).IsRegularParameter
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R lam → H lam = C.leviAverage φ i lam

set_option maxHeartbeats 6800000 in
theorem exists_leviContinuation [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) (i : Fin C.l) :
    ∃ H : X → ℂ, C.HasLeviContinuation φ i H := by
  let rho := MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  let test := φ ∘ adelicHomeomorph F N
  have htest := hφ.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hS hs hcalc
  have ht := (fam).memLp_normOneInducedRestriction J (hK).isCompact rho hs hcalc htest
  have hG := (fam).connectedReductive
  have hU := (fam).isUnipotentRadical J
  have hm := (fam).isIso_subgroupMultiplication_levi_radical J
  have hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  have hmax := standardCompactPoints_isMaximalCompact F N
  obtain ⟨m, ψ, q, D, hψ, hD, hq, R, hexp⟩ :=
    MainTermFamily.intertwiningSquareIntegrableExpansion F G P M ((fam).U J) P M ((fam).U J)
      ((fam).A J) ((fam).A J) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) hA hT ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) (C.ret i) (C.w i).val (C.c i) hG hU hU hm (C.retract i)
      (C.conjugation i) K₀ hK hK rho hs hcalc test hmax hρ htest
  obtain ⟨B, hB⟩ := (fam).exists_imaginaryExpansion_pairing_bound J J hK hK (C.ret i)
    (C.w i).val (C.c i) (C.retract i) (C.conjugation i) rho hs hcalc hmax hρ htest ht hψ hq ⟨R, hexp⟩
  let ν₀ := (dK).prod dM
  let v (j : Fin m) := fun z => (res) (ψ j) z * conj ((res) test z)
  have hv (j) : Integrable (v j) ν₀ :=
    ((fam).memLp_normOneInducedRestriction J (hK).isCompact rho hs hcalc (hψ j)).integrable_mul ht.star
  let H (lam : X) := (C.scale : ℂ) * ∫ z, (∑ j, q j lam * (res) (ψ j) z) * conj ((res) test z) ∂ν₀
  have hi (lam : X) : Integrable (fun z => (∑ j, q j lam * (res) (ψ j) z) * conj ((res) test z)) ν₀ := by
    simp only [Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun j _ => (hv j).const_mul _
  refine ⟨H, ⟨⋂ _ : Fin m, D, fun x hx => Set.mem_iInter.mpr fun _ => hD hx, ?_⟩,
    ⟨‖(C.scale : ℂ)‖ * B, fun x => ?_⟩, R, fun lam hreg => ?_⟩
  · let : FiniteDimensional ℂ X := EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) hG
    let c := fun j => (C.scale : ℂ) * ∫ z, v j z ∂ν₀
    have he : H = fun lam => ∑ j, q j lam * c j := by
      funext lam
      unfold H
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ (fun j _ => (hv j).const_mul (q j lam)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      exact mul_left_comm _ _ _
    rw [he]
    exact MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const hq c
  · unfold H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x (hD ⟨x, rfl⟩)) (norm_nonneg _)
  · let : IsFiniteMeasure dM := connectedReductiveFiniteVolume F M
      ((fam).isCompatible J).levi.isConnectedReductive
    unfold H leviAverage
    congr 1
    refine (integral_prod _ (hi lam)).trans ?_
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    unfold inducingLeviPairingAt leviPairing
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [leviPairingIntegrand, map_comp_apply_of_hom]
    let pt := AdelicGroupPoints.map F P G ((fam).p J)
      (AdelicGroupPoints.map F M P ((fam).l J) x.out.val) * k.val
    exact congrArg (· * conj ((res) test (k, x))) (hexp lam hreg pt).symm

/-- On every sufficiently regular singleton plane the continuation gives the
unweighted coefficient of the datum Gram formula. -/
theorem HasLeviContinuation.exists_initialPlane_eq {C : DatumGramContour F a d hd}
    {φ : AdelicGL F N → ℂ} {i : Fin C.l} {H : X → ℂ}
    (h : C.HasLeviContinuation φ i H) (hb : 0 < b) :
    ∃ R : ℝ, ∀ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) → ∀ v,
      H (datumBlockParameter F (cuspidalDatumShape d hd)
        ((datumSingletonChart d hb).planeParameter u v)) = C.initialPlaneCoefficient φ u i v := by
  obtain ⟨R, hR⟩ := h.2.2
  refine ⟨R, fun u hu v => ?_⟩
  obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v
  rw [datumSingletonChart_parameter, ← C.point_centrePoint, initialPlaneCoefficient,
    LinearEquiv.symm_apply_apply]
  apply hR
  exact (EisensteinLine.isRegularParameter_add_imaginaryParameter ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 _ _).mpr hu

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
