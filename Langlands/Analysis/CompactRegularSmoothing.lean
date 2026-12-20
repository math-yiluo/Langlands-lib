import Langlands.Analysis.CompactSubgroupSmoothing
import Langlands.Analysis.CompactFibreIntegral
import Langlands.Analysis.FiniteDimensionalKernelOperator
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Hilbert–Schmidt averages in a compact regular model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Filter

namespace Langlands.Analysis.OperatorIdeals

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsProbabilityMeasure ν] (E : Type*) [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]

/-- The integral operator of the continuous kernel `f(x⁻¹y) id`. -/
def compactRightConvolution (f : C(X,ℂ)) : Lp E 2 ν →L[ℂ] Lp E 2 ν :=
  finiteDimensionalKernelOperator ν ⟨fun p => f (p.1⁻¹ * p.2) • ContinuousLinearMap.id ℂ E,
    (f.continuous.comp (continuous_fst.inv.mul continuous_snd)).smul continuous_const⟩

theorem isHilbertSchmidt_compactRightConvolution (f : C(X,ℂ)) :
    IsHilbertSchmidt (compactRightConvolution ν E f) :=
  isHilbertSchmidt_finiteDimensionalKernelOperator _ _

variable {E} [SecondCountableTopology X] [ν.IsMulLeftInvariant]

private theorem convolution_continuous (f : C(X,ℂ)) (u : C(X,E)) :
    compactRightConvolution ν E f (ContinuousMap.toLp 2 ν ℂ u) =
      ∫ k, f k • ContinuousMap.toLp 2 ν ℂ (⟨fun x => u (x * k), by fun_prop⟩ : C(X,E)) ∂ν := by
  let T := ContinuousMap.toLp 2 ν ℂ (E := E)
  let d : C(X,C(X,E)) := (⟨fun p => u (p.2 * p.1), by fun_prop⟩ : C(X × X,E)).curry
  have hi : Integrable (fun k => f k • d k) ν :=
    (f.continuous.smul d.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ k, f k • T (d k) ∂ν) = T (∫ k, f k • d k ∂ν) := by
    rw [← T.integral_comp_comm hi]
    simp only [map_smul]
  change _ = ∫ k, f k • T (d k) ∂ν
  rw [he]
  apply Lp.ext
  unfold compactRightConvolution
  refine (finiteDimensionalKernelOperator_ae_apply _ _ _).trans ?_
  refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) _).symm
  refine Eventually.of_forall fun x => ?_
  rw [ContinuousMap.integral_apply hi]
  calc
    _ = ∫ y, f (x⁻¹ * y) • u y ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) u] with y hy
      rw [hy]
      rfl
    _ = _ := by
      rw [← integral_mul_left_eq_self (μ := ν) (fun y => f (x⁻¹ * y) • u y) x]
      simp only [inv_mul_cancel_left]
      rfl

variable [ν.IsMulRightInvariant] [ν.WeaklyRegular]

/-- Identify the kernel integral on a vector using any continuous `L²` orbit
representing its right translates, with an exceptional set allowed for each translate. -/
theorem compactRightConvolution_apply (f : C(X,ℂ)) (v : Lp E 2 ν)
    (φ : X → Lp E 2 ν) (hc : Continuous φ)
    (hφ : ∀ k, (φ k : X → E) =ᵐ[ν] fun x => v (x * k)) :
    compactRightConvolution ν E f v = ∫ k, f k • φ k ∂ν := by
  let K := compactRightConvolution ν E f
  let T := ContinuousMap.toLp 2 ν ℂ (E := E)
  let R (k : X) : Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 ν :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right ν k)
  have hr (k : X) (u : Lp E 2 ν) : (R k u : X → E) =ᵐ[ν] fun x => u (x * k) :=
    Lp.coeFn_compMeasurePreserving u (measurePreserving_mul_right ν k)
  have hrv (k : X) : R k v = φ k := Lp.ext ((hr k v).trans (hφ k).symm)
  have hle (w : Lp E 2 ν) : ‖K w - ∫ k, f k • φ k ∂ν‖ ≤ ‖f‖ * ‖w - v‖ := by
    refine (ContinuousMap.toLp_denseRange E ν ℂ (p := 2) (by norm_num)).induction_on
      (p := fun t => ‖K t - ∫ k, f k • φ k ∂ν‖ ≤ ‖f‖ * ‖t - v‖) w
      (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    let d : C(X,C(X,E)) := (⟨fun p => u (p.2 * p.1), by fun_prop⟩ : C(X × X,E)).curry
    have hru (k : X) : R k (T u) = T (d k) := by
      refine Lp.ext ((hr k (T u)).trans (EventuallyEq.trans ?_
        (ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (d k)).symm))
      exact (measurePreserving_mul_right ν k).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) u)
    have hi : Integrable (fun k => f k • T (d k)) ν :=
      (f.continuous.smul (T.continuous.comp d.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun k => f k • φ k) ν :=
      (f.continuous.smul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [K]
    rw [convolution_continuous ν f u]
    change ‖(∫ k, f k • T (d k) ∂ν) - _‖ ≤ _
    rw [← integral_sub hi hj]
    have hb (k : X) : ‖f k • T (d k) - f k • φ k‖ ≤ ‖f‖ * ‖T u - v‖ := by
      rw [← hru, ← hrv, ← smul_sub, ← map_sub, norm_smul, LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm k) (norm_nonneg _)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun k => f k • T (d k) - f k • φ k) (Eventually.of_forall hb)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle v))

variable [T2Space X] {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (j : X → G) (σ : G →* H →L[ℂ] H)

/-- A model inside finitely many copies of the right regular representation
with a bounded left inverse gives Hilbert–Schmidt averages. -/
theorem HasHilbertSchmidtAverages.of_regular (hn : ∀ k w, ‖σ (j k) w‖ = ‖w‖)
    (hc : ∀ w, Continuous fun k => σ (j k) w)
    (J : H →L[ℂ] Lp E 2 ν) (P : Lp E 2 ν →L[ℂ] H) (hp : ∀ w, P (J w) = w)
    (hj : ∀ k w, (J (σ (j k) w) : X → E) =ᵐ[ν] fun x => J w (x * k)) :
    HasHilbertSchmidtAverages ν j σ := by
  let : CompactSpace (Set.univ : Set X) := isCompact_iff_compactSpace.mp isCompact_univ
  let a : C((Set.univ : Set X),X) := ⟨Subtype.val, continuous_subtype_val⟩
  let B := compactFibreIntegral (L := Set.univ) ν id measurable_id (measure_ne_top _ _)
    (fun k => σ (j k)) hn (fun w => (hc w).aestronglyMeasurable)
  let A := B.comp (ContinuousMap.compCLM ℂ ℂ a)
  have he (f : C(X,ℂ)) (w : H) : A f w = ∫ k, f k • σ (j k) w ∂ν :=
    compactFibreIntegral_apply (L := Set.univ) ν id measurable_id (measure_ne_top _ _)
      (fun k => σ (j k)) hn (fun z => (hc z).aestronglyMeasurable) f f.continuous
      (fun k hk => (hk (Set.mem_univ k)).elim) w
  refine ⟨A,fun f => ?_,he⟩
  have heq : A f = P.comp ((compactRightConvolution ν E f).comp J) := by
    ext w
    have hi : Integrable (fun k => f k • σ (j k) w) ν :=
      (f.continuous.smul (hc w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hJ : J (A f w) = compactRightConvolution ν E f (J w) := by
      rw [he, ← J.integral_comp_comm hi, compactRightConvolution_apply ν f (J w)
        (fun k => J (σ (j k) w)) (J.continuous.comp (hc w)) (fun k => hj k w)]
      simp only [map_smul]
    change A f w = P (compactRightConvolution ν E f (J w))
    rw [← hJ, hp]
  rw [heq]
  exact isHilbertSchmidt_postcomp _ P
    (isHilbertSchmidt_precomp _ J (isHilbertSchmidt_compactRightConvolution ν E f))

/-- For an isometric embedding, the adjoint supplies the left inverse. -/
theorem HasHilbertSchmidtAverages.of_isometry (hn : ∀ k w, ‖σ (j k) w‖ = ‖w‖)
    (hc : ∀ w, Continuous fun k => σ (j k) w)
    (J : H →ₗᵢ[ℂ] Lp E 2 ν)
    (hj : ∀ k w, (J (σ (j k) w) : X → E) =ᵐ[ν] fun x => J w (x * k)) :
    HasHilbertSchmidtAverages ν j σ := by
  refine of_regular ν j σ hn hc J.toContinuousLinearMap J.toContinuousLinearMap.adjoint ?_ hj
  intro w
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map w z

end Langlands.Analysis.OperatorIdeals
