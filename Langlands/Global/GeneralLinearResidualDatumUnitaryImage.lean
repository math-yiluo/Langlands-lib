import Langlands.Global.GeneralLinearResidualDatumUnitaryValues
import Langlands.Global.GeneralLinearResidualDatumUnitarySigns
import Langlands.Global.AdelicImaginaryIntertwiningFiniteFamilies

/-! # Imaginary intertwining images in the Levi coefficient -/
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


local notation "ρ" => MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
local notation "hG₀" => isConnectedReductive_generalLinear F (Fin N)
local notation "Ad" => AdelicGroupPoints F G
local notation "Z" => (Fin b → ℂ)
local notation "B₀" => cuspidalDatumShape d hd

/-- Square-integrable inducing forms for the standard parabolic of the given datum. -/
abbrev datumSquareForms : Submodule ℂ (Ad → ℂ) :=
  squareIntegrableInducedForms ((fam).p J) ((fam).l J) (hK).isCompact ρ (hG₀).smoothDimension_spec
    (adelicDifferentialCommutator_of_smooth F G (hG₀).smoothDimension_spec) ((fam).iU J)

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)
open Langlands.Analysis.Meromorphic
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "res" => StandardParabolicFamily.normOneInducedRestriction (family F N) J (K := K₀)
local notation "X" => ComplexCharacterParameter F P

local notation "V" => datumSquareForms F a d hd

/-- The function `u` represents the value on `v` of the continued intertwiner
at an imaginary block parameter, by a finite square-integrable expansion. -/
def IsUnitaryImage (i : Fin C.l) (v : Ad → ℂ) (z : Z) (u : Ad → ℂ) : Prop :=
  (∀ j, (z j).re = 0) ∧ v ∈ V ∧
    ∃ (m : ℕ) (ψ : Fin m → Ad → ℂ) (q : Fin m → X → ℂ) (D : Set X),
      IsRegularIntertwiningExpansion hK hK ρ (hG₀).smoothDimension_spec
        (adelicDifferentialCommutator_of_smooth F G (hG₀).smoothDimension_spec) ((fam).iU J) ((fam).l J)
        ((fam).rootPresentation J) ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
        (fam).maximalSplit.isSplitSubtorus.1 ((fam).iU J) ((fam).l J) (C.ret i)
        (C.w i).val (C.c i) v ψ q D ∧
      ∀ y, u y = ∑ j, q j (datumBlockParameter F B₀ z) * ψ j y

/-- The scaled integral of an output against the original inducing form. -/
def imagePairing (v u : Ad → ℂ) : ℂ :=
  (C.scale : ℂ) * ∫ z, (res) u z * conj ((res) v z) ∂(dK).prod dM

theorem imagePairing_neg (v u : Ad → ℂ) : C.imagePairing v (-u) = -C.imagePairing v u := by
  simp only [imagePairing, normOneInducedRestriction, Pi.neg_apply, neg_mul, integral_neg, mul_neg]

theorem exists_unitaryImage (i : Fin C.l) {v : Ad → ℂ} (hv : v ∈ V) {z : Z}
    (hz : ∀ j, (z j).re = 0) : ∃ u, C.IsUnitaryImage i v z u := by
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hU := (fam).isUnipotentRadical J
  obtain ⟨m,ψ,q,D,hψ,hD,hq,hR⟩ :=
    MainTermFamily.intertwiningSquareIntegrableExpansion F G P M ((fam).U J) P M ((fam).U J)
      ((fam).A J) ((fam).A J) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
        (fam).maximalSplit.isSplitSubtorus.1 ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) (C.ret i) (C.w i).val (C.c i) (fam).connectedReductive hU hU
      ((fam).isIso_subgroupMultiplication_levi_radical J) (C.retract i) (C.conjugation i)
      K₀ hK hK ρ (hG₀).smoothDimension_spec
      (adelicDifferentialCommutator_of_smooth F G (hG₀).smoothDimension_spec) v (standardCompactPoints_isMaximalCompact F N) hρ hv
  exact ⟨fun y => ∑ j, q j (datumBlockParameter F B₀ z) * ψ j y,
    hz,hv,m,ψ,q,D,⟨hψ,hD,hq,hR⟩,fun _ => rfl⟩

variable {C} {i : Fin C.l}

theorem IsUnitaryImage.mem {v u : Ad → ℂ} {z : Z} (hu : C.IsUnitaryImage i v z u) : u ∈ V := by
  obtain ⟨_,_,m,ψ,q,D,h,he⟩ := hu
  have eq : u = ∑ j, q j (datumBlockParameter F B₀ z) • ψ j := by
    funext y
    simp only [he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  exact (V).sum_mem fun j _ => (V).smul_mem _ (h.1 j)

set_option maxHeartbeats 6700000 in
theorem HasUnitaryValues.eq_imagePairing {φ : AdelicGL F N → ℂ} {g : Fin C.l → Z → ℂ}
    (h : C.HasUnitaryValues φ g) {u : Ad → ℂ} {z : Z}
    (hu : C.IsUnitaryImage i (φ ∘ adelicHomeomorph F N) z u) :
    g i z = C.imagePairing (φ ∘ adelicHomeomorph F N) u := by
  obtain ⟨hz,htest,m,ψ,q,D,⟨hψ,hD,hq,R,hexp⟩,he⟩ := hu
  let rho := MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  let test := φ ∘ adelicHomeomorph F N
  have ht := (fam).memLp_normOneInducedRestriction J (hK).isCompact rho hs hcalc htest
  have hG := (fam).connectedReductive
  have hmax := standardCompactPoints_isMaximalCompact F N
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
  have hH : C.HasLeviContinuation φ i H := by
    refine ⟨⟨⋂ _ : Fin m, D, fun x hx => Set.mem_iInter.mpr fun _ => hD hx, ?_⟩,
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
  rw [h i H hH z hz]
  unfold H imagePairing
  apply congrArg ((C.scale : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with y
  unfold normOneInducedRestriction
  rw [he]

theorem HasUnitaryValues.neg_of_images {φ : AdelicGL F N → ℂ} {g : Fin C.l → Z → ℂ}
    (h : C.HasUnitaryValues φ g) {j : Fin C.l} {u : Ad → ℂ} {z : Z}
    (hi : C.IsUnitaryImage i (φ ∘ adelicHomeomorph F N) z u)
    (hj : C.IsUnitaryImage j (φ ∘ adelicHomeomorph F N) z (-u)) :
    g j z = -g i z := by
  rw [h.eq_imagePairing hi, h.eq_imagePairing hj, imagePairing_neg]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
