import Langlands.Analysis.LocalizedDistributionFourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth local densities for elliptic weak solutions -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Every point of `U` has an open neighborhood on whose supported tests the
distribution is integration against a smooth density. -/
def HasSmoothLocalDensityOn (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ V : Opens E, x ∈ V ∧ (V : Set E) ⊆ U ∧
    ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧
      ∀ f : 𝓓(Ω, ℂ), tsupport (f : E → ℂ) ⊆ V →
        Integrable (fun y ↦ f y * v y) ∧ T f = ∫ y, f y * v y

namespace CoordinateScalarOperator

variable {d r : ℕ} (D : CoordinateScalarOperator E d r)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_smoothCoefficientExtension (hD : ∀ k w, ContDiffOn ℝ ∞ (D.coefficient k w) Ω)
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ P : CoordinateScalarOperator E d r, (∀ k w, ContDiff ℝ ∞ (P.coefficient k w)) ∧
      P.basis = D.basis ∧ ∀ k w, EqOn (P.coefficient k w) (D.coefficient k w) K := by
  obtain ⟨s, hs, hKs, hsΩ⟩ :=
    normal_exists_closure_subset K.isCompact.isClosed Ω.isOpen hK
  obtain ⟨χ, hχ, _, hχs, hχK⟩ :=
    exists_contDiff_support_eq_eq_one_iff hs K.isCompact.isClosed hKs (n := (⊤ : ℕ∞))
  let P : CoordinateScalarOperator E d r :=
    ⟨D.basis, fun k w x ↦ χ x • D.coefficient k w x⟩
  refine ⟨P, fun k w ↦ contDiff_iff_contDiffAt.mpr ?_, rfl, fun k w x hx ↦ ?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.smul ((hD k w).contDiffAt (Ω.isOpen.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hx' : x ∈ (closure s)ᶜ := fun h ↦ hx (hsΩ h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      change χ y • D.coefficient k w y = 0
      rw [notMem_support.mp (fun h ↦ hy (subset_closure (hχs ▸ h))), zero_smul]
  · change χ x • D.coefficient k w x = D.coefficient k w x
    rw [(hχK x).mp hx, one_smul]

/-- An elliptic weak solution localized by a test supported in the elliptic
region has a smooth density. -/
theorem exists_smooth_density_compact_of_elliptic
    (hD : ∀ k w, ContDiffOn ℝ ∞ (D.coefficient k w) Ω)
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) (hEll : D.IsEllipticOn K)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (hT : ∀ f, T (D.testAction hD f) = 0)
    (χ : 𝓓_{K}(E, ℂ)) :
    ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧ ∀ g : 𝓢(E, ℂ),
      compactLocalizedDistribution hK T χ g = ∫ x, g x * v x := by
  obtain ⟨P, hP, hb, hcoeff⟩ := D.exists_smoothCoefficientExtension hD hK
  have hEllP : P.IsEllipticOn K := by
    intro x hx ξ hξ hzero
    apply hEll x hx ξ hξ
    simpa only [principalSymbol, hb, hcoeff _ _ hx] using hzero
  have hTP (g : 𝓓_{K}(E, ℂ)) :
      T (P.testAction (fun k w ↦ (hP k w).contDiffOn) (TestFunction.ofSupportedIn hK g)) = 0 := by
    let f := TestFunction.ofSupportedIn hK g
    have heq : P.testAction (fun k w ↦ (hP k w).contDiffOn) f = D.testAction hD f := by
      apply TestFunction.ext
      intro x
      change P.action (g : E → ℂ) x = D.action (g : E → ℂ) x
      by_cases hx : x ∈ K
      · simp only [action, hb, hcoeff _ _ hx]
      · have ho : x ∉ tsupport (g : E → ℂ) := fun h ↦ hx (g.tsupport_subset h)
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ho (P.tsupport_action_subset g h)),
          image_eq_zero_of_notMem_tsupport (fun h ↦ ho (D.tsupport_action_subset g h))]
    change T (P.testAction (fun k w ↦ (hP k w).contDiffOn) f) = 0
    rw [heq]
    exact hT f
  exact exists_smooth_density_compactLocalizedDistribution hK T χ
    (P.rapidDecay_compactPlaneWaveEvaluation hP hK hEllP T hTP χ)

/-- A distribution annihilating the test action of a smooth coordinate operator
has a smooth local density on every open set where the operator is elliptic. -/
theorem hasSmoothLocalDensityOn_of_elliptic
    (hD : ∀ k w, ContDiffOn ℝ ∞ (D.coefficient k w) Ω)
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hEll : D.IsEllipticOn U)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (hT : ∀ f, T (D.testAction hD f) = 0) :
    HasSmoothLocalDensityOn T U := by
  intro x hx
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let b : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let K : Compacts E := ⟨Metric.closedBall x (δ / 2), isCompact_closedBall _ _⟩
  have hKU : (K : Set E) ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδU
  have hK : (K : Set E) ⊆ Ω := hKU.trans hUΩ
  let V : Opens E := ⟨Metric.ball x (δ / 4), Metric.isOpen_ball⟩
  have hVK : (V : Set E) ⊆ K :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  let χ : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
    (Complex.ofRealCLM.contDiff.comp b.contDiff) (by
      apply (support_comp_subset Complex.ofReal_zero (b : E → ℝ)).trans
      rw [b.support_eq]
      exact Metric.ball_subset_closedBall)
  obtain ⟨v, hv, hDensity⟩ :=
    D.exists_smooth_density_compact_of_elliptic hD hK (hEll.mono hKU) T hT χ
  refine ⟨V, Metric.mem_ball_self (by positivity), hVK.trans hKU, v, hv, fun f hf ↦ ?_⟩
  refine ⟨(f.contDiff.continuous.mul hv.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right, ?_⟩
  let g : 𝓢(E, ℂ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  have hχf : TestFunction.ofSupportedIn hK (compactSchwartzTestMultiplier χ g) = f := by
    apply TestFunction.ext
    intro y
    change compactSchwartzTestMultiplier χ g y = f y
    rw [compactSchwartzTestMultiplier_apply]
    change (b y : ℂ) * f y = f y
    by_cases hy : y ∈ V
    · rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf h)), mul_zero]
  have h := hDensity g
  change T (TestFunction.ofSupportedIn hK (compactSchwartzTestMultiplier χ g)) =
    ∫ y, f y * v y at h
  rwa [hχf] at h

end CoordinateScalarOperator

end Langlands.Analysis
