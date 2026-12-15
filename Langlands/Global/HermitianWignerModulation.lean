import Langlands.Global.HermitianWignerBounds
import Langlands.Global.HermitianLevelLift

/-! # Quadratic modulation of Hermitian Wigner tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

open Langlands.Algebra

variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))

section Trace
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)

/-- The symmetric representative of a functional restricted to the symmetric subspace. -/
def frameModulationParameter (u : Dual R D) : D :=
  ∑ i, u (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B)) • (1 ⊗ₜ[ℚ] (c i : B) : D)

theorem frameModulationParameter_symmetric (u : Dual R D) :
    σ.baseChange R (frameModulationParameter σ c R u) = frameModulationParameter σ c R u := by
  unfold frameModulationParameter
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, AlgebraInvolution.baseChange_tmul, show σ (c i : B) = _ from
    sub_eq_zero.mp (c i).property, LinearMap.id_apply]

theorem frameModulationParameter_trace (u : Dual R D) {x : D} (hx : σ.baseChange R x = x) :
    regularTrace R D (frameModulationParameter σ c R u * x) = u x := by
  conv_rhs => rw [← traceLevelLift_of_symmetric σ c R hx]
  rw [frameModulationParameter,Finset.sum_mul,map_sum]
  change _ = u (∑ i, traceLevelLinear σ c R x i • (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B) : D))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

/-- Rational frequencies give the same symmetric parameter at both sets of places. -/
def rationalModulationParameter (u : Dual ℚ B) : rationalLevels σ :=
  ∑ i, u (traceLevelBasis σ c i : B) • c i

theorem frameModulationParameter_rational (u : Dual ℚ B) :
    frameModulationParameter σ c R (u.baseChange R) = 1 ⊗ₜ[ℚ] (rationalModulationParameter σ c u : B) := by
  change _ = 1 ⊗ₜ[ℚ] ((rationalLevels σ).subtype (∑ i, u (traceLevelBasis σ c i : B) • c i))
  rw [map_sum,TensorProduct.tmul_sum,frameModulationParameter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Dual.baseChange_apply_tmul,smul_assoc,one_smul,map_smul,TensorProduct.tmul_smul]
  rfl

end Trace

private theorem traceValue_sub {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (τ : AlgebraInvolution R E) (d t : E) (ht : τ t = t) (x z : E × E × E) :
    frameTraceValue τ d t (z - x) = frameTraceValue τ d t z + frameTraceValue τ d t x +
      -frameTracePolar τ d x (frameRight t z) := by
  have he : frameTraceValue τ d t (-x) = frameTraceValue τ d t x := by
    simp [frameTraceValue,framePair]
  have hn : frameTracePolar τ d (-x) (frameRight t z) = -frameTracePolar τ d x (frameRight t z) := by
    change framePolarMap τ d (-x) _ = -(framePolarMap τ d x _)
    rw [map_neg,LinearMap.neg_apply]
  rw [sub_eq_neg_add,frameTraceValue_add _ _ ht,he,hn,add_comm (frameTraceValue τ d t x)]

variable (u : Dual ℝ (ℝ ⊗[ℚ] B)) (v : Dual (FiniteAdeles ℚ) (FiniteAdeles ℚ ⊗[ℚ] B))

/-- Split quadratic character, using cycles for the real parameter. -/
def frameModulationCharacter (p : Z) :=
  splitCharacter (u (realFrameValue σ a p.1)) (v (finiteFrameValue σ a p.2))

omit [IsSimpleRing B] in
theorem continuous_frameModulationCharacter : Continuous (frameModulationCharacter σ a u v) :=
  continuous_splitCharacter (u.toContinuousLinearMap.continuous.comp
    ((realFrameValue_smooth σ a).continuous.comp continuous_fst))
    ((IsModuleTopology.continuous_of_linearMap v).comp ((continuous_finiteFrameValue σ a).comp continuous_snd))

omit [IsSimpleRing B] [Module.Finite ℚ B] in
theorem adelicFrameModulation_cycles (f : Z → ℂ) :
    adelicFrameModulation σ a ((2 * Real.pi) • u) v f =
      fun x => f x * (frameModulationCharacter σ a u v x : ℂ) := by
  funext x
  rw [adelicFrameModulation, frameModulationCharacter, splitCharacter,Circle.coe_mul,mul_assoc]
  rfl

/-- Linear map giving the polar term of the modulation. -/
def frameModulationShift (x : Z) : Z :=
  (frameRight (frameModulationParameter σ c ℝ u) x.1,
    frameRight (frameModulationParameter σ c Af v) x.2)

theorem frameModulationCharacter_sub (x z : Z) :
    frameModulationCharacter σ a u v (z - x) = frameModulationCharacter σ a u v z *
      frameModulationCharacter σ a u v x * (P x (frameModulationShift σ c u v z))⁻¹ := by
  have hr : σ.baseChange ℝ (realLevel σ a) = realLevel σ a := by
    rw [realLevel, AlgebraInvolution.baseChange_tmul, sub_eq_zero.mp a.property]
    rfl
  have hf : σ.baseChange Af (finiteLevel σ a) = finiteLevel σ a := by
    rw [finiteLevel, AlgebraInvolution.baseChange_tmul, sub_eq_zero.mp a.property]
    rfl
  have he (y : Z) : frameModulationCharacter σ a u v y =
      splitCharacter (frameTraceValue (σ.baseChange ℝ) (realLevel σ a) (frameModulationParameter σ c ℝ u) y.1)
        (frameTraceValue (σ.baseChange Af) (finiteLevel σ a) (frameModulationParameter σ c Af v) y.2) := by
    rw [frameTraceValue,frameTraceValue,frameModulationParameter_trace σ c ℝ u (framePair_swap _ _ hr _ _),
      frameModulationParameter_trace σ c Af v (framePair_swap _ _ hf _ _)]
    rfl
  simp only [he,Prod.fst_sub,Prod.snd_sub,traceValue_sub _ _ _ (frameModulationParameter_symmetric σ c ℝ u),
    traceValue_sub _ _ _ (frameModulationParameter_symmetric σ c Af v),splitCharacter_add,splitCharacter_neg]
  rfl

theorem phaseWigner_modulation (f : Z → ℂ) (x y : Z) :
    phaseWigner μ₀ P (adelicFrameModulation σ a ((2 * Real.pi) • u) v f) x y =
      (frameModulationCharacter σ a u v x : ℂ) * phaseWigner μ₀ P f x (y - frameModulationShift σ c u v x) := by
  rw [adelicFrameModulation_cycles]
  exact phaseWigner_quadratic μ₀ P f (adelicFramePairing_add_right σ a) _ _
    (frameModulationCharacter_sub σ a c u v) x y

private def inverseRealShear (t : A) : (X × X) →ₗ[ℝ] (X × X) where
  toFun p := (p.1, p.2 + frameRight t p.1)
  map_add' x y := by simp [frameRight_add,add_add_add_comm]
  map_smul' k x := by simp [frameRight,smul_add]

omit [IsSimpleRing B] in
private theorem inverseShear_bound (t : A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ x y : X, ‖(x,y)‖ ≤ C * ‖(x,y - frameRight t x)‖ := by
  let T := (inverseRealShear t).toContinuousLinearMap
  refine ⟨max 1 ‖T‖,le_max_left _ _,fun x y => ?_⟩
  have he : T (x,y - frameRight t x) = (x,y) := Prod.ext rfl (sub_add_cancel _ _)
  exact le_trans (he ▸ T.le_opNorm (x,y - frameRight t x) : ‖(x,y)‖ ≤ ‖T‖ * ‖(x,y - frameRight t x)‖)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {b σ a}

include c in
theorem IsFrameWignerTest.modulation_cycles {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) :
    IsFrameWignerTest b σ a (adelicFrameModulation σ a ((2 * Real.pi) • u) v f) := by
  have hc : Continuous (adelicFrameModulation σ a ((2 * Real.pi) • u) v f) := by
    rw [adelicFrameModulation_cycles]
    exact h.1.mul (continuous_subtype_val.comp (continuous_frameModulationCharacter σ a u v))
  obtain ⟨C,hC,hb⟩ := inverseShear_bound (frameModulationParameter σ c ℝ u)
  refine ⟨hc,?_,h.2.2.transport id _ (fun _ x _ => x)
    (fun _ x y => y - frameModulationShift σ c u v x) ?_ ?_ C hC (fun _ x y => hb x.1 y.1)⟩
  · obtain ⟨-,L,hL,φ,hφ⟩ := h.2.1
    refine ⟨hc.measurable,L,hL,φ,fun x => ?_⟩
    rw [adelicFrameModulation_cycles,norm_mul,Circle.norm_coe,mul_one]
    exact hφ x
  · intro _ x y
    rw [phaseWigner_modulation b σ a c u v f x y,norm_mul,Circle.norm_coe,one_mul]
  intro K hK
  let S := fun p : Xf × Xf => (p.1,p.2 + frameRight (frameModulationParameter σ c Af v) p.1)
  refine ⟨S '' K,hK.image (by unfold S frameRight; fun_prop),fun _ x y hxy => ⟨_,hxy,?_⟩⟩
  exact Prod.ext rfl (sub_add_cancel _ _)

theorem IsFrameWignerTest.modulation {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) :
    IsFrameWignerTest b σ a (adelicFrameModulation σ a u v f) := by
  have he := IsFrameWignerTest.modulation_cycles (finBasis ℚ (rationalLevels σ))
    ((2 * Real.pi)⁻¹ • u) v h
  rwa [smul_inv_smul₀ (by positivity : 2 * Real.pi ≠ 0)] at he

end Langlands.Global.WeilSiegel
