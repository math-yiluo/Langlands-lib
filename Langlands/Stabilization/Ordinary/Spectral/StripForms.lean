import Langlands.Stabilization.Ordinary.Spectral.ExpansionStrip
import Langlands.Stabilization.Ordinary.Spectral.LeviForms

/-! # Estimates for multiplier evaluations on a fixed strip -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory
open scoped Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {r q k : ℝ}

/-- Functions of the multiplier bounded on bounded tests by a constant
multiple of the supremum of the transform on a single Hermitian strip. -/
def stripForms (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) : Submodule ℂ ((V → ℂ) → ℂ) where
  carrier := {D | ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ U : ℝ, 0 < U → (∀ y : HermitianStrip ρ r, ‖laplace g y.z‖ ≤ U) → ‖D g‖ ≤ C * U}
  zero_mem' := by
    refine ⟨0, le_rfl, fun _ _ _ _ _ _ _ => ?_⟩
    simp
  add_mem' := by
    rintro D E ⟨a, ha, hd⟩ ⟨b, hb, he⟩
    refine ⟨a+b, add_nonneg ha hb, fun N hN g hg U hU hu => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hd N hN g hg U hU hu) (he N hN g hg U hU hu))
  smul_mem' := by
    rintro c D ⟨a, ha, hd⟩
    refine ⟨‖c‖*a, mul_nonneg (norm_nonneg _) ha, fun N hN g hg U hU hu => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd N hN g hg U hU hu) (norm_nonneg _)

namespace stripForms

variable {D E : (V → ℂ) → ℂ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem congr (hd : D ∈ stripForms ρ r)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → E g = D g) : E ∈ stripForms ρ r := by
  obtain ⟨C, hc, hb⟩ := hd
  refine ⟨C, hc, fun N hN g hg U hU hu => ?_⟩
  rw [he N hN g hg]
  exact hb N hN g hg U hU hu

theorem integral {F : (V → ℂ) → X → ℂ} {c : X → ℝ} (hc : Integrable c μ)
    (hb : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, ‖laplace g y.z‖ ≤ U) → ∀ᵐ x ∂μ, ‖F g x‖ ≤ c x * U) :
    (fun g => ∫ x, F g x ∂μ) ∈ stripForms ρ r := by
  refine ⟨∫ x, ‖c x‖ ∂μ, integral_nonneg fun x => norm_nonneg _, fun N hN g hg U hU hu => ?_⟩
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hc.norm.mul_const U)
  filter_upwards [hb N hN g hg U hU hu] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hU.le)

/-- The scalar identity can be checked almost everywhere for each test,
with no measurable choice of a strip representative. -/
theorem integral_scalar {F : (V → ℂ) → X → ℂ} {d : X → ℂ} (hd : Integrable d μ)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      ∀ᵐ x ∂μ, ∃ y : HermitianStrip ρ r, F g x = d x * laplace g y.z) :
    (fun g => ∫ x, F g x ∂μ) ∈ stripForms ρ r := by
  refine integral hd.norm ?_
  intro N hN g hg U hU hu
  filter_upwards [he N hN g hg] with x hx
  obtain ⟨y, hy⟩ := hx
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)

theorem leviTerm (T : LeviTerm ρ r) : T.value ∈ stripForms ρ r := by
  let d := heightDensity T.s T.c T.F
  have h : (fun g => ∫ x, d x * T.family.restriction g x) ∈ stripForms ρ r := by
    apply integral_scalar d.integrable
    exact fun _ _ _ _ => Filter.Eventually.of_forall fun x => ⟨T.family.point x, rfl⟩
  apply congr h
  intro N _ g hg
  exact T.family.atZero_eq T.s T.c (fun i => T.F i) d (integral_heightDensity T.s T.c T.F) hg

theorem leviForms_le : leviForms ρ r ≤ stripForms ρ r := by
  rintro D ⟨J, s, T, hT⟩
  have h : (∑ j ∈ s, (T j).value) ∈ stripForms ρ r :=
    Submodule.sum_mem _ fun j _ => leviTerm (T j)
  exact congr h (fun N hN g hg => by rw [Finset.sum_apply, hT N hN g hg])

end stripForms

variable {B A D : ℝ → (V → ℂ) → ℂ}

/-- The cost of the correction may vary with the positive radius.
Only the width of its strip must be uniform. -/
theorem PointwiseEstimate.of_difference (h : PointwiseEstimate ρ A k q)
    (he : ∀ t : ℝ, 0 < t → (fun g => A t g - B t g) ∈ stripForms ρ r) :
    PointwiseEstimate ρ B k (max q r) := by
  refine ⟨h.growth, h.width.trans (le_max_left _ _), fun t ht => ?_⟩
  obtain ⟨C, hC⟩ := h.bound t ht
  obtain ⟨c, hc, hD⟩ := he t ht
  refine ⟨C + c, fun N hN g hg U hU hu => ?_⟩
  have hq : ∀ y : HermitianStrip ρ q, ‖laplace g y.z‖ ≤ U := fun y =>
    hu ⟨y.z, fun v => (y.bound v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)), y.hermitian⟩
  have hr : ∀ y : HermitianStrip ρ r, ‖laplace g y.z‖ ≤ U := fun y =>
    hu ⟨y.z, fun v => (y.bound v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)), y.hermitian⟩
  have hl : c ≤ c * Real.exp (k * N) := le_mul_of_one_le_right hc
    (Real.one_le_exp_iff.mpr (mul_nonneg h.growth hN.le))
  calc
    ‖B t g‖ = ‖A t g - (A t g - B t g)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A t g‖ + ‖A t g - B t g‖ := norm_sub_le _ _
    _ ≤ C * Real.exp (k * N) * U + c * Real.exp (k * N) * U :=
      add_le_add (hC N hN g hg U hU hq)
        ((hD N hN g hg U hU hr).trans (mul_le_mul_of_nonneg_right hl hU.le))
    _ = _ := by rw [add_mul C c, add_mul]

theorem LeviExpansion.pointwise (hd : LeviExpansion ρ r D)
    (he : Estimate ρ (fun t g => B t g - D t g)) : ∃ k q, PointwiseEstimate ρ B k q := by
  obtain ⟨k, q, h⟩ := he.pointwise
  refine ⟨k, max q r, h.of_difference ?_⟩
  intro t ht
  have hm : D t ∈ leviForms ρ r := hd ⟨t, ht.le⟩
  simpa only [sub_right_comm, sub_self, zero_sub, Pi.neg_def] using
    (stripForms ρ r).neg_mem (stripForms.leviForms_le hm)

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
