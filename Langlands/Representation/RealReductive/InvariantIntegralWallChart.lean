import Langlands.Representation.RealReductive.InvariantIntegralExtensionChart
import Langlands.Analysis.GenericSegmentSmoothExtension

/-!
# The walls of the ρ-cover in an exponential chart

Fix a θ-stable Cartan subalgebra `𝔥` of a group with connected real points, a positive system
`P` and a point `x₀` of the ρ-cover `H̃`. In the exponential chart `Y ↦ x₀ · exp~ Y` of `H̃` at
`x₀`, with `Y` in `V = 𝔥 ∩ ⁰𝔤`, the character of a root `β` reads `Y ↦ ξ_β(x₀) e^{β(Y)}`
(`chartRoot`). On a small ball around `0` this value is `1` exactly when `ξ_β(x₀) = 1` and
`β(Y) = 0`, so near `x₀` the walls of `H̃` are pieces of hyperplanes of `V`.

This module proves that a function smooth off the walls of the noncompact imaginary roots, with
bounded derivatives near the walls and without jumps across them, extends smoothly over the
chart (`contDiffOn_extendFrom_chart`). The hyperplane geometry feeds the Euclidean extension
theorem `Langlands.Analysis.contDiffOn_extendFrom_of_genericSegments`:

* `subset_closure_chartRegular`: the points of the ball off all walls are dense;
* `subset_closure_genericSegments_chart`: the segments meeting the walls of the noncompact
  imaginary roots only at semiregular points are dense, because a second wall meets the wall
  of `α` in codimension two (`eq_or_eq_neg_of_forall_im_eq_zero`);
* `norm_iteratedFDeriv_chart_le`: the derivatives in the chart are bounded, given bounds for the
  derivatives `∂(u)` on the set `H̃''` off the imaginary walls;
* `exists_tendsto_iteratedFDeriv_chart`: at a semiregular point of the wall of `α` the
  derivatives in the chart have limits, given that the one-sided limits of the derivatives
  `∂(u) F` along the direction `T` with `α(T) = i` agree.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct ContDiff Topology
open Filter Set

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- A complex number of norm less than `2π` whose exponential is `1` is zero. -/
theorem eq_zero_of_exp_eq_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 2 * Real.pi)
    (he : Complex.exp z = 1) : z = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 he
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exfalso
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn' : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
      Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  rw [hn'] at hz
  nlinarith [Real.pi_pos]

/-! ### Roots in the chart -/

section Chart

/-- A root restricted to `V = 𝔥 ∩ ⁰𝔤`, as a continuous linear map `V → ℂ`. -/
def rootCLM (β : 𝔥 →ₗ[ℝ] ℂ) : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (β ∘ₗ R.cartanZeroToCartan 𝔥)

theorem rootCLM_apply (β : 𝔥 →ₗ[ℝ] ℂ) (Y : R.cartanZeroLieAlgebra 𝔥) :
    rootCLM β Y = β (R.cartanZeroToCartan 𝔥 Y) :=
  rfl

/-- The character of the root `β` in the exponential chart at `x₀`:
`Y ↦ ξ_β(x₀) e^{β(Y)}`. -/
def chartRoot (x₀ : R.rhoCover 𝔥 P) (β : 𝔥 →ₗ[ℝ] ℂ) (Y : R.cartanZeroLieAlgebra 𝔥) : ℂ :=
  ((R.cartanRootCharacter 𝔥 β (x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
    Complex.exp (β (R.cartanZeroToCartan 𝔥 Y))

theorem chartRoot_zero (x₀ : R.rhoCover 𝔥 P) (β : 𝔥 →ₗ[ℝ] ℂ) :
    chartRoot x₀ β 0 = ((R.cartanRootCharacter 𝔥 β (x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) := by
  simp [chartRoot]

theorem chartRoot_add (x₀ : R.rhoCover 𝔥 P) (β : 𝔥 →ₗ[ℝ] ℂ) (Y Z : R.cartanZeroLieAlgebra 𝔥) :
    chartRoot x₀ β (Y + Z) = chartRoot x₀ β Y * Complex.exp (β (R.cartanZeroToCartan 𝔥 Z)) := by
  simp only [chartRoot, map_add, Complex.exp_add, mul_assoc]

theorem continuous_chartRoot (x₀ : R.rhoCover 𝔥 P) (β : 𝔥 →ₗ[ℝ] ℂ) :
    Continuous (chartRoot x₀ β) :=
  continuous_const.mul (Complex.continuous_exp.comp (rootCLM β).continuous)

/-- The set of the chart where the roots `β ∈ P` with `p β` have character different from `1`. -/
def chartRegular (x₀ : R.rhoCover 𝔥 P) (p : (𝔥 →ₗ[ℝ] ℂ) → Prop) :
    Set (R.cartanZeroLieAlgebra 𝔥) :=
  {Y | ∀ β ∈ P, p β → chartRoot x₀ β Y ≠ 1}

theorem isOpen_chartRegular (x₀ : R.rhoCover 𝔥 P) (p : (𝔥 →ₗ[ℝ] ℂ) → Prop) :
    IsOpen (chartRegular x₀ p) := by
  classical
  have : chartRegular x₀ p = ⋂ β ∈ P, {Y | p β → chartRoot x₀ β Y ≠ 1} := by
    ext Y
    simp [chartRegular]
  rw [this]
  refine isOpen_biInter_finset fun β _ => ?_
  by_cases hβ : p β
  · simpa [hβ] using (continuous_chartRoot x₀ β).isOpen_preimage _ isOpen_ne
  · simp [hβ]

theorem chartRegular_mono (x₀ : R.rhoCover 𝔥 P) {p q : (𝔥 →ₗ[ℝ] ℂ) → Prop}
    (hpq : ∀ β, q β → p β) : chartRegular x₀ p ⊆ chartRegular x₀ q :=
  fun _ hY β hβ hq => hY β hβ (hpq β hq)

/-- **The small ball.** Around `0` every root `β ∈ P` has `|β(Y)| < 2π`, and the roots whose
character at `x₀` differs from `1` keep a character different from `1`. -/
theorem exists_ball_chartRoot (x₀ : R.rhoCover 𝔥 P) :
    ∃ ρ > 0, ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1) := by
  have h : ∀ β ∈ P, ∀ᶠ Y in 𝓝 (0 : R.cartanZeroLieAlgebra 𝔥),
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1) := by
    intro β _
    refine Filter.Eventually.and ?_ ?_
    · have hc : Continuous fun Y => ‖rootCLM β Y‖ := (rootCLM β).continuous.norm
      refine (hc.tendsto 0).eventually (gt_mem_nhds ?_)
      simpa using Real.two_pi_pos
    · by_cases h1 : chartRoot x₀ β 0 = 1
      · exact Filter.Eventually.of_forall fun Y h => absurd h1 h
      · filter_upwards [(continuous_chartRoot x₀ β).continuousAt.eventually_ne h1] with Y hY
        exact fun _ => hY
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((Filter.eventually_all_finset P).2 h)
  exact ⟨ρ, hρ, hball⟩

variable {x₀ : R.rhoCover 𝔥 P} {ρ : ℝ}

/-- On the small ball, a root's character is `1` exactly on the hyperplane `β = 0`, and only
when `ξ_β(x₀) = 1`. -/
theorem chartRoot_eq_one_iff
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1))
    {Y : R.cartanZeroLieAlgebra 𝔥} (hY : Y ∈ Metric.ball 0 ρ) {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : β ∈ P) :
    chartRoot x₀ β Y = 1 ↔ chartRoot x₀ β 0 = 1 ∧ β (R.cartanZeroToCartan 𝔥 Y) = 0 := by
  constructor
  · intro h
    have h0 : chartRoot x₀ β 0 = 1 := by
      by_contra h0
      exact (hρ Y hY β hβ).2 h0 h
    refine ⟨h0, eq_zero_of_exp_eq_one_of_norm_lt (hρ Y hY β hβ).1 ?_⟩
    rw [chartRoot_zero] at h0
    rwa [chartRoot, h0, one_mul] at h
  · rintro ⟨h0, h⟩
    rw [chartRoot_zero] at h0
    rw [chartRoot, h0, h, Complex.exp_zero, one_mul]

/-- A real functional vanishing where a root vanishes: the real or the imaginary part of the
root, whichever is nonzero. -/
def rootPartCLM (β : 𝔥 →ₗ[ℝ] ℂ) : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℝ :=
  open Classical in
  if Complex.reCLM.comp (rootCLM β) ≠ 0 then Complex.reCLM.comp (rootCLM β)
  else Complex.imCLM.comp (rootCLM β)

theorem rootPartCLM_ne_zero (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
    {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : R.IsCartanRoot 𝔥 β) : rootPartCLM β ≠ 0 := by
  unfold rootPartCLM
  split_ifs with h
  · exact h
  · push Not at h
    intro him
    obtain ⟨Y, hY⟩ := exists_apply_cartanZeroToCartan_ne_zero hR hh hβ
    apply hY
    apply Complex.ext
    · simpa [rootCLM_apply] using congrArg (fun f => f Y) h
    · simpa [rootCLM_apply] using congrArg (fun f => f Y) him

theorem apply_ne_zero_of_rootPartCLM_ne_zero {β : 𝔥 →ₗ[ℝ] ℂ} {Y : R.cartanZeroLieAlgebra 𝔥}
    (h : rootPartCLM β Y ≠ 0) : β (R.cartanZeroToCartan 𝔥 Y) ≠ 0 := by
  intro h0
  apply h
  unfold rootPartCLM
  split_ifs <;> simp [rootCLM_apply, h0]

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include hR hh hP in
/-- **Density of the regular points.** In an open subset of the small ball, the points where no
root of `P` has character `1` are dense. -/
theorem subset_closure_chartRegular
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1))
    {U : Set (R.cartanZeroLieAlgebra 𝔥)} (hU : IsOpen U) (hUρ : U ⊆ Metric.ball 0 ρ)
    (p : (𝔥 →ₗ[ℝ] ℂ) → Prop) :
    U ⊆ closure (U ∩ chartRegular x₀ p) := by
  have hroot : ∀ β ∈ P, R.IsCartanRoot 𝔥 β := fun β hβ => (hP.1 β).2 (Or.inl hβ)
  have h := Langlands.Analysis.subset_closure_forall_ne_zero hU
    (fun β : P => rootPartCLM (β : 𝔥 →ₗ[ℝ] ℂ))
    (fun β => rootPartCLM_ne_zero hR hh (hroot β β.2))
  refine h.trans (closure_mono fun Y hY => ⟨hY.1, fun β hβ _ h1 => ?_⟩)
  exact apply_ne_zero_of_rootPartCLM_ne_zero (hY.2 ⟨β, hβ⟩)
    ((chartRoot_eq_one_iff hρ (hUρ hY.1) hβ).1 h1).2

include hR hh hP in
/-- The character of a root of `P` in the exponential chart. -/
theorem cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot (x₀ : R.rhoCover 𝔥 P)
    {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : β ∈ P) (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanRootCharacter 𝔥 β ((x₀ * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = chartRoot x₀ β Y :=
  cartanRootCharacter_mul_rhoCoverExp hR hh hP ((hP.1 β).2 (Or.inl hβ)) x₀ Y

include hR hh hP in
/-- A point of the chart lies in `chartRegular x₀ p` exactly when its image in `H̃` has
character different from `1` for the roots `β ∈ P` with `p β`. -/
theorem mul_rhoCoverExp_mem_iff (x₀ : R.rhoCover 𝔥 P) (p : (𝔥 →ₗ[ℝ] ℂ) → Prop)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    (∀ β ∈ P, p β → ((R.cartanRootCharacter 𝔥 β ((x₀ * R.rhoCoverExp hR hh hP Y :
        R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) ↔
      Y ∈ chartRegular x₀ p := by
  refine forall₂_congr fun β hβ => ?_
  rw [cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot hR hh hP x₀ hβ]

end Chart

/-! ### The walls of the noncompact imaginary roots -/

section Walls

/-- The real part (`b = true`) or the imaginary part (`b = false`) of a root on `V`. -/
def rootComponentCLM (β : 𝔥 →ₗ[ℝ] ℂ) (b : Bool) : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℝ :=
  if b then Complex.reCLM.comp (rootCLM β) else Complex.imCLM.comp (rootCLM β)

theorem rootComponentCLM_eq_zero {β : 𝔥 →ₗ[ℝ] ℂ} {Y : R.cartanZeroLieAlgebra 𝔥}
    (h : β (R.cartanZeroToCartan 𝔥 Y) = 0) (b : Bool) : rootComponentCLM β b Y = 0 := by
  cases b <;> simp [rootComponentCLM, rootCLM_apply, h]

/-- **Codimension two.** For an imaginary root `α` and a root `β ≠ ±α`, the imaginary part of
`α` and the real or the imaginary part of `β` are linearly independent on `V`. -/
theorem exists_independent_rootComponent (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {α β : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hβ : R.IsCartanRoot 𝔥 β) (hne : β ≠ α) (hne' : β ≠ -α) :
    ∃ b : Bool, ∀ a c : ℝ,
      a • Complex.imCLM.comp (rootCLM α) + c • rootComponentCLM β b = 0 → a = 0 ∧ c = 0 := by
  obtain ⟨Y, hY0, hYβ⟩ : ∃ Y : R.cartanZeroLieAlgebra 𝔥,
      (α (R.cartanZeroToCartan 𝔥 Y)).im = 0 ∧ β (R.cartanZeroToCartan 𝔥 Y) ≠ 0 := by
    by_contra! hcon
    rcases eq_or_eq_neg_of_forall_im_eq_zero hR hh hα hβ hcon with h | h
    exacts [hne h, hne' h]
  obtain ⟨Y₀, hY₀⟩ := exists_apply_cartanZeroToCartan_ne_zero hR hh hα.1
  have hY₀' : (α (R.cartanZeroToCartan 𝔥 Y₀)).im ≠ 0 := fun h0 => hY₀ (Complex.ext (hα.2 _) h0)
  obtain ⟨b, hb⟩ : ∃ b, rootComponentCLM β b Y ≠ 0 := by
    by_cases hre : (β (R.cartanZeroToCartan 𝔥 Y)).re = 0
    · refine ⟨false, ?_⟩
      simp only [rootComponentCLM, Bool.false_eq_true, ite_false, ContinuousLinearMap.coe_comp,
        Function.comp_apply, rootCLM_apply, Complex.imCLM_apply]
      exact fun him => hYβ (Complex.ext hre him)
    · exact ⟨true, by simpa [rootComponentCLM, rootCLM_apply] using hre⟩
  refine ⟨b, fun a c h => ?_⟩
  have h1 := congrArg (fun f : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℝ => f Y) h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, rootCLM_apply, Complex.imCLM_apply, hY0,
    smul_eq_mul, mul_zero, zero_add, zero_apply] at h1
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right hb
  subst hc
  have h2 := congrArg (fun f : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℝ => f Y₀) h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, rootCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, zero_mul, add_zero, zero_apply] at h2
  exact ⟨(mul_eq_zero.1 h2).resolve_right hY₀', rfl⟩

/-- **The semiregular points** of the ball: points on the wall of exactly one noncompact
imaginary root `α ∈ P` and on no wall of another root of `P`. -/
def chartSemiregular (x₀ : R.rhoCover 𝔥 P) (ρ : ℝ) : Set (R.cartanZeroLieAlgebra 𝔥) :=
  {Y | Y ∈ Metric.ball 0 ρ ∧ ∃ α ∈ P, R.IsNoncompactImaginaryCartanRoot 𝔥 α ∧
    chartRoot x₀ α Y = 1 ∧ ∀ β ∈ P, β ≠ α → chartRoot x₀ β Y ≠ 1}

variable {x₀ : R.rhoCover 𝔥 P} {ρ : ℝ}

/-- **Generic segments are dense.** In the small ball, the pairs of points off the walls of the
noncompact imaginary roots joined by a segment that meets these walls only at finitely many
semiregular points are dense. -/
theorem subset_closure_genericSegments_chart (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1)) :
    Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ ×ˢ Metric.ball 0 ρ ⊆
      closure {p | Langlands.Analysis.IsGenericSegment
        (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) (chartSemiregular x₀ ρ)
        p.1 p.2} := by
  classical
  have hroot : ∀ β ∈ P, R.IsCartanRoot 𝔥 β := fun β hβ => (hP.1 β).2 (Or.inl hβ)
  let ι₁ := {α : P // R.IsNoncompactImaginaryCartanRoot 𝔥 (α : 𝔥 →ₗ[ℝ] ℂ)}
  let κ := {q : P × P × Bool // ∀ a c : ℝ, a • Complex.imCLM.comp (rootCLM (q.1 : 𝔥 →ₗ[ℝ] ℂ)) +
    c • rootComponentCLM (q.2.1 : 𝔥 →ₗ[ℝ] ℂ) q.2.2 = 0 → a = 0 ∧ c = 0}
  have hℓ : ∀ i : ι₁, Complex.imCLM.comp (rootCLM ((i.1 : P) : 𝔥 →ₗ[ℝ] ℂ)) ≠ 0 := by
    intro i h0
    obtain ⟨Y₀, hY₀⟩ := exists_apply_cartanZeroToCartan_ne_zero hR hh i.2.1.1
    apply hY₀
    refine Complex.ext (i.2.1.2 _) ?_
    simpa [rootCLM_apply] using congrArg (fun f : R.cartanZeroLieAlgebra 𝔥 →L[ℝ] ℝ => f Y₀) h0
  refine Langlands.Analysis.subset_closure_genericSegments_of_hyperplanes Metric.isOpen_ball
    (convex_ball 0 ρ) (fun i : ι₁ => Complex.imCLM.comp (rootCLM ((i.1 : P) : 𝔥 →ₗ[ℝ] ℂ))) hℓ
    (fun j : κ => Complex.imCLM.comp (rootCLM (j.1.1 : 𝔥 →ₗ[ℝ] ℂ)))
    (fun j : κ => rootComponentCLM (j.1.2.1 : 𝔥 →ₗ[ℝ] ℂ) j.1.2.2) (fun j => j.2) ?_ ?_ ?_
  · -- off the hyperplanes, no noncompact imaginary wall is met
    intro z hz hℓz α hα hnc h1
    have h0 := ((chartRoot_eq_one_iff hρ hz hα).1 h1).2
    exact hℓz ⟨⟨α, hα⟩, hnc⟩ (by simp [rootCLM_apply, h0])
  · -- the singular points lie on the hyperplanes
    intro z hz hzA
    simp only [chartRegular, mem_ofPred_eq, not_forall, not_not] at hzA
    obtain ⟨α, hα, hnc, h1⟩ := hzA
    have h0 := ((chartRoot_eq_one_iff hρ hz hα).1 h1).2
    exact ⟨⟨⟨α, hα⟩, hnc⟩, by simp [rootCLM_apply, h0]⟩
  · -- off the codimension-two subspaces, the singular points are semiregular
    intro z hz hzA hfg
    simp only [chartRegular, mem_ofPred_eq, not_forall, not_not] at hzA
    obtain ⟨α, hα, hnc, h1⟩ := hzA
    have h0 := ((chartRoot_eq_one_iff hρ hz hα).1 h1).2
    refine ⟨hz, α, hα, hnc, h1, fun β hβ hne hβ1 => ?_⟩
    have hne' : β ≠ -α := fun h => hP.2.1 α hα (h ▸ hβ)
    obtain ⟨b, hb⟩ := exists_independent_rootComponent hR hh hnc.1 (hroot β hβ) hne hne'
    have hβ0 := ((chartRoot_eq_one_iff hρ hz hβ).1 hβ1).2
    rcases hfg ⟨(⟨α, hα⟩, ⟨β, hβ⟩, b), hb⟩ with h | h
    · exact h (by simp [rootCLM_apply, h0])
    · exact h (rootComponentCLM_eq_zero hβ0 b)

end Walls

/-! ### Smooth extension over the walls -/

section Extension

variable {x₀ : R.rhoCover 𝔥 P} {ρ : ℝ}
variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include hR hh hP in
/-- A function smooth on `H̃_{In-reg}` is smooth on the corresponding set of the chart. -/
theorem contDiffOn_chart {E : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    (x₀ : R.rhoCover 𝔥 P) :
    ContDiffOn ℝ ∞ (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y))
      (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) := fun Y hY =>
  (contDiffAt_mul_rhoCoverExp hR hh hP hE x₀
    ((mul_rhoCoverExp_mem_iff hR hh hP x₀ _ Y).2 hY)).contDiffWithinAt

include hR hh hP in
/-- **Bounded derivatives in the chart.** If the derivatives `∂(u) E` are bounded on `H̃''`, then
on the part of the small ball off the walls of the noncompact imaginary roots the derivatives
of `E` in the chart are bounded: by continuity from the points off all walls, and from the
values on the tuples of basis vectors. -/
theorem norm_iteratedFDeriv_chart_le
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1))
    {E : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    (hbd : ∀ word : List (R.cartanZeroLieAlgebra 𝔥), ∃ K : ℝ,
      ∀ x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P, ‖R.rhoCoverIteratedDerivative 𝔥 P word E x‖ ≤ K)
    (k : ℕ) :
    ∃ C : ℝ, ∀ z ∈ chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥) ∩ Metric.ball 0 ρ,
      ‖iteratedFDeriv ℝ k (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)) z‖ ≤ C := by
  classical
  have hA : IsOpen (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) :=
    isOpen_chartRegular x₀ _
  have hsm := contDiffOn_chart hR hh hP hE x₀
  let b := Module.finBasis ℝ (R.cartanZeroLieAlgebra 𝔥)
  choose K hK using fun r : Fin k → Fin (Module.finrank ℝ (R.cartanZeroLieAlgebra 𝔥)) =>
    hbd (List.ofFn fun i => b (r i))
  have hK'0 : 0 ≤ ∑ r, |K r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, fun z hz => Langlands.Analysis.norm_le_of_forall_basis_le b _ hK'0 fun r => ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |K r|) (fun r _ => abs_nonneg (K r))
      (Finset.mem_univ r)))
  have hc : ContinuousOn (iteratedFDeriv ℝ k fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y))
      (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) :=
    (hsm.continuousOn_iteratedFDerivWithin (m := k)
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)).le hA.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen k hA hz).symm)
  have hcont : ContinuousAt (fun w => ‖iteratedFDeriv ℝ k
      (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)) w (fun i => b (r i))‖) z :=
    ((continuous_eval_const _).continuousAt.comp
      (hc.continuousAt (hA.mem_nhds hz.1))).norm
  have hz' := subset_closure_chartRegular hR hh hP hρ (hA.inter Metric.isOpen_ball)
    inter_subset_right (fun _ => True) hz
  refine Langlands.Analysis.le_of_mem_closure_of_forall_le hz' hcont continuousAt_const
    fun w hw => ?_
  rw [← Langlands.Analysis.lineDerivWord_ofFn hA hsm k _ w hw.1.1,
    ← rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP]
  exact hK r _ ((mul_rhoCoverExp_mem_iff hR hh hP x₀ (R.IsImaginaryCartanRoot 𝔥) w).2
    (chartRegular_mono x₀ (fun _ _ => trivial) hw.2))

include hR hh hP in
/-- **Limits at the semiregular points.** Let `E` be smooth on `H̃_{In-reg}`, equal to `F` on the
regular set, with the derivatives `∂(u) E` bounded on `H̃''`. Suppose that for every
noncompact imaginary root `α ∈ P` there is `T ∈ V` with `α(T) = i` such that, at the points of
the wall of `α` on no other wall, the one-sided limits of the derivatives `∂(u) F` along
`t ↦ x · exp~(t T)` agree. Then at every semiregular point of the chart every derivative of
`E` in the chart has a limit from off the walls. -/
theorem exists_tendsto_iteratedFDeriv_chart
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1))
    {E F : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    (hEF : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = F x)
    (hbd : ∀ word : List (R.cartanZeroLieAlgebra 𝔥), ∃ K : ℝ,
      ∀ x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P, ‖R.rhoCoverIteratedDerivative 𝔥 P word E x‖ ≤ K)
    (hjump : ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
      ∃ T : R.cartanZeroLieAlgebra 𝔥, (α (R.cartanZeroToCartan 𝔥 T)).im = 1 ∧
        ∀ x : R.rhoCover 𝔥 P,
          ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
          (∀ β ∈ P, β ≠ α → β ≠ -α →
            ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
          ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (L₁ L₂ : ℂ),
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
              (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[>] 0) (𝓝 L₁) →
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
              (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[<] 0) (𝓝 L₂) →
            L₁ = L₂)
    (k : ℕ) {s : R.cartanZeroLieAlgebra 𝔥} (hs : s ∈ chartSemiregular x₀ ρ) :
    ∃ L, Tendsto (iteratedFDeriv ℝ k (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)))
      (𝓝[chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)] s) (𝓝 L) := by
  classical
  obtain ⟨hsρ, α, hα, hnc, hα1, hother⟩ := hs
  obtain ⟨hα0, hαs⟩ := (chartRoot_eq_one_iff hρ hsρ hα).1 hα1
  have hA : IsOpen (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) :=
    isOpen_chartRegular x₀ _
  have hsm := contDiffOn_chart hR hh hP hE x₀
  -- a ball around `s` meeting no other wall
  have hev : ∀ᶠ z in 𝓝 s, z ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ ∧
      ∀ β ∈ P, β ≠ α → chartRoot x₀ β z ≠ 1 := by
    refine (show ∀ᶠ z in 𝓝 s, z ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ from
      Metric.isOpen_ball.mem_nhds hsρ).and ((Filter.eventually_all_finset P).2 fun β hβ => ?_)
    by_cases hβα : β = α
    · exact Filter.Eventually.of_forall fun _ h => absurd hβα h
    · filter_upwards [(continuous_chartRoot x₀ β).continuousAt.eventually_ne
        (hother β hβ hβα)] with z hz
      exact fun _ => hz
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_chart_le hR hh hP hρ hE hbd (k + 1)
  obtain ⟨T, hT, hTjump⟩ := hjump α hα hnc
  have hℓs : Complex.imCLM.comp (rootCLM α) s = 0 := by simp [rootCLM_apply, hαs]
  have hℓT : Complex.imCLM.comp (rootCLM α) T = 1 := by simpa [rootCLM_apply] using hT
  -- off the wall of `α`, the points near `s` are regular
  have hreg : ∀ z ∈ Metric.ball s r₁, Complex.imCLM.comp (rootCLM α) z ≠ 0 →
      z ∈ chartRegular x₀ (fun _ => True) := by
    intro z hz hℓz β hβ _ h1
    obtain ⟨hzρ, hzβ⟩ := hball z hz
    by_cases hβα : β = α
    · subst hβα
      apply hℓz
      simp [rootCLM_apply, ((chartRoot_eq_one_iff hρ hzρ hβ).1 h1).2]
    · exact hzβ β hβ hβα h1
  have hregA : chartRegular x₀ (fun _ => True) ⊆
      chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥) :=
    chartRegular_mono x₀ fun _ _ => trivial
  have hlt : ((k : ℕ) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)
  refine Langlands.Analysis.exists_tendsto_of_sides
    (φ := iteratedFDeriv ℝ k fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)) (C := C)
    (φ' := fun z => continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => R.cartanZeroLieAlgebra 𝔥) ℂ
      (iteratedFDeriv ℝ (k + 1) (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)) z))
    (fun z hz => ?_) hr₁ (Complex.imCLM.comp (rootCLM α)) (fun z hz hne => ?_)
    (fun z hz hzA hne => ?_) (fun z hz => ?_) (by rw [hℓT]; exact one_pos) ?_
  · -- the derivative of the `k`-th derivative
    have hdiff : DifferentiableOn ℝ
        (iteratedFDeriv ℝ k fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y))
        (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) :=
      (hsm.differentiableOn_iteratedFDerivWithin (m := k) hlt hA.uniqueDiffOn).congr
        (fun z hz => (iteratedFDerivWithin_of_isOpen k hA hz).symm)
    have := ((hdiff z hz).differentiableAt (hA.mem_nhds hz)).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at this
  · rw [hℓs] at hne
    exact hregA (hreg z hz hne)
  · rw [hℓs] at hne
    apply hzA α hα hnc
    refine (chartRoot_eq_one_iff hρ (hball z hz).1 hα).2 ⟨hα0, Complex.ext (hnc.1.2 _) ?_⟩
    simpa [rootCLM_apply] using hne
  · rw [LinearIsometryEquiv.norm_map]
    exact hC z ⟨hz.1, (hball z hz.2).1⟩
  · -- no jump: compare with the one-sided limits of the derivatives of `F`
    intro L₁ L₂ h₁ h₂
    ext v
    have hxα : ((R.cartanRootCharacter 𝔥 α ((x₀ * R.rhoCoverExp hR hh hP s : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 := by
      rw [cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot hR hh hP x₀ hα]
      exact hα1
    have hxβ : ∀ β ∈ P, β ≠ α → β ≠ -α →
        ((R.cartanRootCharacter 𝔥 β ((x₀ * R.rhoCoverExp hR hh hP s : R.rhoCover 𝔥 P) :
          R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1 := fun β hβ hne _ => by
      rw [cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot hR hh hP x₀ hβ]
      exact hother β hβ hne
    have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ), s + t • T ∈ Metric.ball s r₁ := by
      have hc : Continuous fun t : ℝ => s + t • T :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this (Metric.ball_mem_nhds s hr₁)
    have heq : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
        iteratedFDeriv ℝ k (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y)) (s + t • T) v =
          R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P (List.ofFn v) F)
            (R.rhoCoverCurve 𝔥 P ((x₀ * R.rhoCoverExp hR hh hP s : R.rhoCover 𝔥 P) :
              R.cartanSubgroup 𝔥 × ℂˣ) (t • T)) := by
      filter_upwards [hcurve] with t ht ht0
      have hℓt : Complex.imCLM.comp (rootCLM α) (s + t • T) ≠ 0 := by
        rw [map_add, map_smul, hℓs, hℓT, smul_eq_mul, mul_one, zero_add]
        exact ht0
      have hz := hreg _ ht hℓt
      rw [rhoCoverExtend_rhoCoverCurve hR hh hP, ← mul_rhoCoverExp_add hR hh hP,
        rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP,
        ← Langlands.Analysis.lineDerivWord_ofFn hA hsm k v _ (hregA hz)]
      refine (Langlands.Analysis.lineDerivWord_eventuallyEq _ ?_).eq_of_nhds
      filter_upwards [(isOpen_chartRegular x₀ (fun _ => True)).mem_nhds hz] with w hw
      have hw' := (mul_rhoCoverExp_mem_iff hR hh hP x₀ (fun _ => True) w).2 hw
      exact hEF _ fun β hβ => hw' β hβ trivial
    have hev₁ := (eventually_nhdsWithin_of_eventually_nhds heq).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    have hev₂ := (eventually_nhdsWithin_of_eventually_nhds heq).and
      (self_mem_nhdsWithin : Set.Iio (0 : ℝ) ∈ 𝓝[<] 0)
    have ht₁ := ((continuous_eval_const v).tendsto L₁).comp h₁
    have ht₂ := ((continuous_eval_const v).tendsto L₂).comp h₂
    exact hTjump _ hxα hxβ (List.ofFn v) (L₁ v) (L₂ v)
      (ht₁.congr' (hev₁.mono fun t ht => ht.1 (ne_of_gt ht.2)))
      (ht₂.congr' (hev₂.mono fun t ht => ht.1 (ne_of_lt ht.2)))

include hR hh hP in
/-- **Smooth extension over the walls in a chart.** Under the hypotheses of
`exists_tendsto_iteratedFDeriv_chart`, the extension by limits of `Y ↦ E (x₀ · exp~ Y)` from
the points off the walls of the noncompact imaginary roots is smooth on the small ball. -/
theorem contDiffOn_extendFrom_chart
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1))
    {E F : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    (hEF : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = F x)
    (hbd : ∀ word : List (R.cartanZeroLieAlgebra 𝔥), ∃ K : ℝ,
      ∀ x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P, ‖R.rhoCoverIteratedDerivative 𝔥 P word E x‖ ≤ K)
    (hjump : ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
      ∃ T : R.cartanZeroLieAlgebra 𝔥, (α (R.cartanZeroToCartan 𝔥 T)).im = 1 ∧
        ∀ x : R.rhoCover 𝔥 P,
          ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
          (∀ β ∈ P, β ≠ α → β ≠ -α →
            ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
          ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (L₁ L₂ : ℂ),
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
              (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[>] 0) (𝓝 L₁) →
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
              (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[<] 0) (𝓝 L₂) →
            L₁ = L₂) :
    ContDiffOn ℝ ∞ (extendFrom (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥))
      (fun Y => E (x₀ * R.rhoCoverExp hR hh hP Y))) (Metric.ball 0 ρ) := by
  refine Langlands.Analysis.contDiffOn_extendFrom_of_genericSegments Metric.isOpen_ball
    (isOpen_chartRegular x₀ _)
    ((subset_closure_chartRegular hR hh hP hρ Metric.isOpen_ball subset_rfl _).trans
      (closure_mono inter_subset_right))
    (subset_closure_genericSegments_chart hR hh hP hρ) (contDiffOn_chart hR hh hP hE x₀)
    (fun k x hx => ?_)
    (fun k s hs => exists_tendsto_iteratedFDeriv_chart hR hh hP hρ hE hEF hbd hjump k hs)
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_chart_le hR hh hP hρ hE hbd k
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
  exact ⟨r, hr, C, fun z hz => hC z ⟨hz.1, hsub hz.2⟩⟩

end Extension

end Langlands.RealReductive.RealReductiveGroup
