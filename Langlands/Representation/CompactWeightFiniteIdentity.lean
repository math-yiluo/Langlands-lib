import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Langlands.Representation.Archimedean.CompactSmoothApproximation

/-! # Weights acting as the identity on a finite-dimensional space of functions

Let `X` be a compact space with a probability measure, `x₀ ∈ X`, and `𝒲` a space of
continuous weights on `X` whose closure contains normalized weights concentrated near
`x₀`. If `X` acts on a set `Y` with `x₀` acting trivially, then for every finite-dimensional
space `𝒱` of functions on `Y` that is stable under the action, with continuous orbit
functions, a single weight of `𝒲` averages every element of `𝒱` to itself. -/

noncomputable section

open MeasureTheory Filter Topology

set_option autoImplicit false

namespace Langlands.CompactWeightFiniteIdentity

universe uX uY

variable {X : Type uX} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {Y : Type uY}

/-- **A weight reproducing a finite-dimensional space.** Let `μ` be a probability measure on a
compact space `X`, let `x₀ ∈ X` and let `𝒲` be a space of continuous complex weights on `X`
such that every neighbourhood of `x₀` carries a weight `a` in the closure of `𝒲` vanishing
outside it, with `∫ a = 1` and `∫ ‖a‖ = 1`. Let `act : Y → X → Y` satisfy `act y x₀ = y`,
and let `𝒱` be a finite-dimensional space of complex functions on `Y` that contains
`y ↦ s (act y x)` for all `s ∈ 𝒱` and `x ∈ X`, such that `x ↦ s (act y x)` is continuous.
Then there is `b ∈ 𝒲` with `∫ b(x) s(act y x) dμ(x) = s(y)` for all `s ∈ 𝒱` and `y ∈ Y`. -/
def CompactWeightFiniteIdentityStatement
    {X : Type uX} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type uY} (μ : Measure X) (x₀ : X) (𝒲 : Submodule ℂ C(X, ℂ)) (act : Y → X → Y)
    (𝒱 : Submodule ℂ (Y → ℂ)) : Prop :=
  IsProbabilityMeasure μ →
  (∀ U ∈ 𝓝 x₀, ∃ a ∈ closure (𝒲 : Set C(X, ℂ)), (∀ x, a x ≠ 0 → x ∈ U) ∧
      (∫ x, a x ∂μ) = 1 ∧ (∫ x, ‖a x‖ ∂μ) = 1) →
  (∀ y, act y x₀ = y) → FiniteDimensional ℂ 𝒱 →
  (∀ s ∈ 𝒱, ∀ x, (fun y => s (act y x)) ∈ 𝒱) →
  (∀ s ∈ 𝒱, ∀ y, Continuous fun x => s (act y x)) →
  ∃ b ∈ 𝒲, ∀ s ∈ 𝒱, ∀ y, ∫ x, b x * s (act y x) ∂μ = s y

theorem compactWeightFiniteIdentity (μ : Measure X) (x₀ : X) (𝒲 : Submodule ℂ C(X, ℂ))
    (act : Y → X → Y) (𝒱 : Submodule ℂ (Y → ℂ)) :
    CompactWeightFiniteIdentityStatement μ x₀ 𝒲 act 𝒱 := by
  classical
  intro hμ hbump hx₀ hfin hstable hcont
  obtain ⟨d, bs, mm, p, coef, hb, hdec⟩ :=
    Langlands.Archimedean.InductionStages.exists_decomposition 𝒱
  let ι := Σ i : Fin d, Fin (mm i)
  let P : ι → Y := fun q => p q.1 q.2
  let Fo : C(X, Fin d × ι → ℂ) :=
    ⟨fun x j => bs j.1 (act (P j.2) x), continuous_pi fun j => hcont _ (hb j.1) _⟩
  have hint (c : C(X, ℂ)) : Integrable (fun x => c x • Fo x) μ :=
    (c.continuous.smul Fo.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hscalar (c : C(X, ℂ)) (i : Fin d) (y : Y) :
      Integrable (fun x => c x * bs i (act y x)) μ :=
    (c.continuous.mul (hcont _ (hb i) y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(X, ℂ) →ₗ[ℂ] (Fin d × ι → ℂ) :=
    { toFun := fun c => ∫ x, c x • Fo x ∂μ
      map_add' := fun c c' => by
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (hint c) (hint c')
      map_smul' := fun z c => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul z _ }
  have hL (c : C(X, ℂ)) : L c = ∫ x, c x • Fo x ∂μ := rfl
  let 𝒰 := 𝒲.map L
  have hclosed : IsClosed (𝒰 : Set (Fin d × ι → ℂ)) := Submodule.closed_of_finiteDimensional 𝒰
  have hmem : Fo x₀ ∈ closure (𝒰 : Set (Fin d × ι → ℂ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hU : {x : X | ‖Fo x - Fo x₀‖ < ε / 2} ∈ 𝓝 x₀ := by
      refine IsOpen.mem_nhds (isOpen_lt (Fo.continuous.sub continuous_const).norm
        continuous_const) ?_
      simp only [Set.mem_ofPred_eq, sub_self, norm_zero]
      exact half_pos hε
    obtain ⟨a, haW, haU, ha1, hanorm⟩ := hbump _ hU
    have h1 : ‖(∫ x, a x • Fo x ∂μ) - Fo x₀‖ ≤ ε / 2 :=
      Langlands.Archimedean.CompactSmoothAverage.norm_integral_average_sub_le_of_support μ a Fo
        (Fo x₀) ha1 hanorm (fun x hx => (haU x hx).le)
    set δ : ℝ := ε / (2 * (‖Fo‖ + 1)) with hδ
    have hδpos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨b, hbW, hab⟩ := Metric.mem_closure_iff.mp haW δ hδpos
    have h2 : ‖(∫ x, a x • Fo x ∂μ) - ∫ x, b x • Fo x ∂μ‖ ≤ δ * ‖Fo‖ := by
      rw [← integral_sub (hint a) (hint b)]
      have hbound : ∀ᵐ x ∂μ, ‖a x • Fo x - b x • Fo x‖ ≤ δ * ‖Fo‖ :=
        Eventually.of_forall fun x => by
          rw [← sub_smul, norm_smul]
          have hx : ‖a x - b x‖ ≤ δ :=
            ((a - b).norm_coe_le_norm x).trans (by rw [← dist_eq_norm]; exact hab.le)
          exact mul_le_mul hx (Fo.norm_coe_le_norm x) (norm_nonneg _) hδpos.le
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
    refine ⟨L b, ⟨b, hbW, rfl⟩, ?_⟩
    have h3 : δ * ‖Fo‖ < ε / 2 := by
      rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg Fo]
    rw [hL]
    calc dist (Fo x₀) (∫ x, b x • Fo x ∂μ)
        = ‖(Fo x₀ - ∫ x, a x • Fo x ∂μ) + ((∫ x, a x • Fo x ∂μ) - ∫ x, b x • Fo x ∂μ)‖ := by
          rw [dist_eq_norm]; abel_nf
      _ ≤ ‖Fo x₀ - ∫ x, a x • Fo x ∂μ‖ +
          ‖(∫ x, a x • Fo x ∂μ) - ∫ x, b x • Fo x ∂μ‖ := norm_add_le _ _
      _ < ε := by rw [norm_sub_rev] at h1; linarith
  rw [hclosed.closure_eq] at hmem
  obtain ⟨b, hbW, hbL⟩ := Submodule.mem_map.mp hmem
  have hpt (i : Fin d) (q : ι) : ∫ x, b x * bs i (act (P q) x) ∂μ = bs i (P q) := by
    have hq := congrArg (fun v : Fin d × ι → ℂ => v (i, q)) hbL
    simp only [hL] at hq
    have hFo : Fo x₀ (i, q) = bs i (P q) := by
      change bs i (act (P q) x₀) = bs i (P q)
      rw [hx₀]
    rw [hFo] at hq
    rw [← hq]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d × ι => ℂ)
      (i, q)).integral_comp_comm (hint b)
  refine ⟨b, hbW, fun s hs y => ?_⟩
  have hsx : ∀ z, s z = ∑ i, (∑ l, coef i l * s (p i l)) * bs i z := fun z => by
    conv_lhs => rw [hdec s hs]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hval (q : ι) : ∫ x, b x * s (act (P q) x) ∂μ = s (P q) := by
    have hfun : (fun x => b x * s (act (P q) x)) =
        fun x => ∑ i, (∑ l, coef i l * s (p i l)) * (b x * bs i (act (P q) x)) :=
      funext fun x => by
        rw [hsx (act (P q) x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, integral_finsetSum _ fun i _ => (hscalar b i (P q)).const_mul _, hsx (P q)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hpt]
  have : FiniteDimensional ℂ 𝒱 := hfin
  have hA : (fun y => ∫ x, b x * s (act y x) ∂μ) ∈ 𝒱 :=
    Langlands.Archimedean.InductionStages.integral_mem μ 𝒱
      (w := fun x y => b x * s (act y x)) (fun x => 𝒱.smul_mem (b x) (hstable s hs x))
      (fun y => (b.continuous.mul (hcont s hs y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have heq : (fun y => ∫ x, b x * s (act y x) ∂μ) = s := by
    rw [hdec _ hA]
    conv_rhs => rw [hdec s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ => congrArg (coef i l * ·) (hval ⟨i, l⟩)
  exact congrFun heq y

end Langlands.CompactWeightFiniteIdentity
