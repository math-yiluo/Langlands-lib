import Langlands.Analysis.CoordinateScalarOperatorTests
import Langlands.Analysis.ScaledPlaneWaveRemainder
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Iterated oscillatory tests for an elliptic operator -/

noncomputable section

open Function Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Params" => (Dual × ℝ) × E

/-- Multiply a fixed-support test by the plane wave of a real covector. -/
def fixedSupportPlaneWaveTest {K : Compacts E} (ξ : Dual) (u : 𝓓_{K}(E, ℂ)) :
    𝓓_{K}(E, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset ((contDiff_planeWave ξ).mul u.contDiff)
    ((support_mul_subset_right _ _).trans u.support_subset)

@[simp] theorem fixedSupportPlaneWaveTest_apply {K : Compacts E} (ξ : Dual)
    (u : 𝓓_{K}(E, ℂ)) (x : E) :
    fixedSupportPlaneWaveTest ξ u x = planeWave ξ x * u x := rfl

namespace CoordinateScalarOperator

variable {d r : ℕ} (D : CoordinateScalarOperator E d r)

/-- Starting with the input amplitude, divide by the leading symbol using the
given multiplier and take the scaled remainder at each step. -/
def planeWaveRemainderAmplitude (a : Dual × E → ℂ) (u : E → ℂ) : ℕ → Params → ℂ
  | 0, q => u q.2
  | n + 1, q => D.scaledPlaneWaveRemainder q.1.1 q.1.2
      (fun x ↦ a (q.1.1, x) * planeWaveRemainderAmplitude a u n (q.1, x)) q.2

theorem contDiff_planeWaveRemainderAmplitude (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w))
    {a : Dual × E → ℂ} (ha : ContDiff ℝ ∞ a) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ ∞ (D.planeWaveRemainderAmplitude a u n) := by
  induction n with
  | zero => exact hu.comp contDiff_snd
  | succ n ih =>
    let b (q : Params) := a (q.1.1, q.2) * D.planeWaveRemainderAmplitude a u n q
    have hb : ContDiff ℝ ∞ b := (ha.comp (contDiff_fst.fst.prodMk contDiff_snd)).mul ih
    change ContDiff ℝ ∞ (fun q : Params ↦
      D.scaledPlaneWaveRemainder q.1.1 q.1.2 (fun x ↦ b (q.1, x)) q.2)
    exact D.contDiff_scaledPlaneWaveRemainder_family (P := Dual × ℝ) hD
      contDiff_fst contDiff_snd hb

theorem tsupport_planeWaveRemainderAmplitude_subset (a : Dual × E → ℂ) (u : E → ℂ)
    (n : ℕ) (ξ : Dual) (ε : ℝ) :
    tsupport (fun x ↦ D.planeWaveRemainderAmplitude a u n ((ξ, ε), x)) ⊆ tsupport u := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    let b (x : E) := D.planeWaveRemainderAmplitude a u n ((ξ, ε), x)
    change tsupport (D.scaledPlaneWaveRemainder ξ ε (fun x ↦ a (ξ, x) * b x)) ⊆ tsupport u
    exact (D.tsupport_scaledPlaneWaveRemainder_subset ξ ε _).trans
      ((tsupport_mul_subset_right (f := fun x ↦ a (ξ, x)) (g := b)).trans ih)

private theorem contDiff_principalSymbol_family (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w)) :
    ContDiff ℝ ∞ (fun q : Dual × E ↦ D.principalSymbol q.2 q.1) := by
  unfold principalSymbol
  apply ContDiff.sum
  intro w _
  apply ((hD (Fin.last r) w).comp contDiff_snd).mul
  apply contDiff_prod
  intro j _
  exact Complex.ofRealCLM.contDiff.comp (contDiff_fst.clm_apply contDiff_const)

private theorem exists_contDiff_eqOn_compact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → ℂ} {s : Set X} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ g : X → ℂ, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  obtain ⟨v, hv, hKv, hvs⟩ := normal_exists_closure_subset hK.isClosed hs hKs
  obtain ⟨χ, hχ, _, hχv, hχK⟩ := exists_contDiff_support_eq_eq_one_iff hv
    hK.isClosed hKv (n := (⊤ : ℕ∞))
  refine ⟨fun x ↦ χ x • f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hs.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hx' : x ∈ (closure v)ᶜ := fun h ↦ hx (hvs h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      rw [notMem_support.mp (fun h ↦ hy (subset_closure (hχv ▸ h))), zero_smul]
  · intro x hx
    change χ x • f x = f x
    rw [(hχK x).mp hx, one_smul]

variable [FiniteDimensional ℝ E]

/-- The leading symbol has a jointly smooth reciprocal on unit covectors
over an elliptic compact set, with a smooth extension to all parameters. -/
theorem exists_smooth_inverse_planeWaveSymbol {K : Set E} (hK : IsCompact K)
    (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w)) (hEll : D.IsEllipticOn K) :
    ∃ a : Dual × E → ℂ, ContDiff ℝ ∞ a ∧
      ∀ ξ : Dual, ‖ξ‖ = 1 → ∀ x ∈ K,
        (Complex.I ^ r * D.principalSymbol x ξ) * a (ξ, x) = 1 := by
  let p := fun q : Dual × E ↦ Complex.I ^ r * D.principalSymbol q.2 q.1
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (D.contDiff_principalSymbol_family hD)
  let s : Set (Dual × E) := {q | p q ≠ 0}
  have hs : IsOpen s := isClosed_singleton.isOpen_compl.preimage hp.continuous
  have hC : IsCompact (Metric.sphere (0 : Dual) 1 ×ˢ K) := (isCompact_sphere _ _).prod hK
  have hCs : Metric.sphere (0 : Dual) 1 ×ˢ K ⊆ s := by
    rintro ⟨ξ, x⟩ ⟨hξ, hx⟩
    have hξ' : ξ ≠ 0 := by
      intro hz
      simp [hz] at hξ
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hEll x hx ξ hξ')
  obtain ⟨a, ha, heq⟩ := exists_contDiff_eqOn_compact hs
    (hp.contDiffOn.inv (fun q hq ↦ hq)) hC hCs
  refine ⟨a, ha, fun ξ hξ x hx ↦ ?_⟩
  have hq : (ξ, x) ∈ Metric.sphere (0 : Dual) 1 ×ˢ K := ⟨by simpa using hξ, hx⟩
  change p (ξ, x) * a (ξ, x) = 1
  rw [heq hq]
  exact mul_inv_cancel₀ (hCs hq)

variable {Ω : Opens E} {K : Compacts E}

/-- A remainder amplitude with fixed covector and scale, viewed as a test with
the original compact support bound. -/
def planeWaveRemainderTest (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w))
    {a : Dual × E → ℂ} (ha : ContDiff ℝ ∞ a) (u : 𝓓_{K}(E, ℂ)) (n : ℕ) (ξ : Dual) (ε : ℝ) :
    𝓓_{K}(E, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset
    ((D.contDiff_planeWaveRemainderAmplitude hD ha u.contDiff n).comp
      (contDiff_const.prodMk contDiff_id))
    ((subset_tsupport _).trans ((D.tsupport_planeWaveRemainderAmplitude_subset a u n ξ ε).trans
      u.tsupport_subset))

omit [FiniteDimensional ℝ E] in
/-- A solution of the transpose equation can be tested successively with the
remainder amplitudes. Each step extracts a factor of minus the scale. -/
theorem eval_planeWaveTest_eq_pow_mul_remainder
    (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w)) (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓓_{K}(E, ℂ), T (D.testAction (fun k w ↦ (hD k w).contDiffOn)
      (TestFunction.ofSupportedIn hK f)) = 0)
    {a : Dual × E → ℂ} (ha : ContDiff ℝ ∞ a) (u : 𝓓_{K}(E, ℂ)) (n : ℕ) (ξ : Dual)
    (hInv : ∀ x ∈ K, (Complex.I ^ r * D.principalSymbol x ξ) * a (ξ, x) = 1)
    {ε : ℝ} (hε : ε ≠ 0) :
    T (TestFunction.ofSupportedIn hK (fixedSupportPlaneWaveTest (ε⁻¹ • ξ) u)) =
      (-(ε : ℂ)) ^ n * T (TestFunction.ofSupportedIn hK (fixedSupportPlaneWaveTest (ε⁻¹ • ξ)
        (D.planeWaveRemainderTest hD ha u n ξ ε))) := by
  let b (m : ℕ) := D.planeWaveRemainderTest hD ha u m ξ ε
  let wave (v : 𝓓_{K}(E, ℂ)) := TestFunction.ofSupportedIn hK
    (fixedSupportPlaneWaveTest (ε⁻¹ • ξ) v)
  have hstep (m : ℕ) : T (wave (b m)) = -(ε : ℂ) * T (wave (b (m + 1))) := by
    let c : 𝓓_{K}(E, ℂ) := ⟨fun x ↦ a (ξ, x) * b m x,
      (ha.comp (contDiff_const.prodMk contDiff_id)).mul (b m).contDiff,
      fun x hx ↦ by simp [(b m).zero_on_compl hx]⟩
    have hmul (x : E) : (Complex.I ^ r * D.principalSymbol x ξ) * c x = b m x := by
      change (Complex.I ^ r * D.principalSymbol x ξ) * (a (ξ, x) * b m x) = b m x
      by_cases hx : x ∈ K
      · rw [← mul_assoc, hInv x hx, one_mul]
      · simp [(b m).zero_on_compl hx]
    have heq : (ε : ℂ) ^ r • D.testAction (fun k w ↦ (hD k w).contDiffOn) (wave c) =
        wave (b m) + (ε : ℂ) • wave (b (m + 1)) := by
      apply TestFunction.ext
      intro x
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        testAction_apply]
      change (ε : ℂ) ^ r * D.action (fun y ↦ planeWave (ε⁻¹ • ξ) y * c y) x =
        planeWave (ε⁻¹ • ξ) x * b m x + (ε : ℂ) * (planeWave (ε⁻¹ • ξ) x * b (m + 1) x)
      rw [← D.scaledPlaneWaveAction_eq ξ hε c.contDiff,
        D.scaledPlaneWaveAction_eq_symbol_add_remainder, hmul]
      change _ = _ + (ε : ℂ) * (planeWave (ε⁻¹ • ξ) x *
        D.scaledPlaneWaveRemainder ξ ε (c : E → ℂ) x)
      ring
    have h := congrArg T heq
    simp only [map_smul, map_add, hT, smul_eq_mul, wave] at h
    change T (wave (b m)) = _
    linear_combination -h
  change T (wave u) = (-(ε : ℂ)) ^ n * T (wave (b n))
  induction n with
  | zero => simp only [pow_zero, one_mul]; rfl
  | succ n ih => rw [ih, hstep n, pow_succ, mul_assoc]

end CoordinateScalarOperator

end Langlands.Analysis
