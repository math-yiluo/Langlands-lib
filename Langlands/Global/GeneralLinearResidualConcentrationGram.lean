import Langlands.Global.GeneralLinearResidualHeightConcentration
import Langlands.Global.GeneralLinearResidualDatumReflection
import Mathlib.Order.Filter.Curry

/-! # Quadratic tests on Gram kernels -/
noncomputable section
open Filter MeasureTheory Langlands.Analysis
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "G" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)
local notation "W" => Equiv.Perm (Fin b)

private theorem exists_coefficients (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ) :
    ∃ c : Y →₀ ℂ, ∀ z : Z, heightTranslateSum c.support c z =
      heightConcentration (heightAverage (a.2 + 1)) s a.1 K z ^ p := by
  have h : heightConcentration (heightAverage (a.2 + 1)) s a.1 K ^ p ∈
      Submodule.span ℂ (Set.range (@heightShiftCharacter b)) :=
    pow_mem (heightConcentration_mem _ _ _ _) _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact ⟨c, fun z => by simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.pow_apply, smul_eq_mul, heightTranslateSum] using congrFun hc z⟩

/-- Finite expansions of the powered tests, indexed by the scale and the
number of subdivisions minus one. -/
def concentrationCoeffs (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ) : Y →₀ ℂ :=
  (exists_coefficients s K p a).choose

theorem concentrationCoeffs_eq (s : Z) (K : ℝ) (p : ℕ) (a : ℝ × ℕ) (z : Z) :
    let c := concentrationCoeffs s K p a
    heightTranslateSum c.support c z = heightConcentration (heightAverage (a.2 + 1)) s a.1 K z ^ p :=
  (exists_coefficients s K p a).choose_spec z

/-- Evaluate a finite quadratic combination after translating the second entry. -/
def gramTest (c : Y →₀ ℂ) (u : Y) (A : G) : ℂ :=
  ∑ y ∈ c.support, ∑ t ∈ c.support, conj (c y) * (c t * A y (t + u))

/-- Kernels whose tests vanish in the successive limits, for every fixed
translate of the second argument. The scale is the outer variable. -/
def concentrationGram (s : Z) (K : ℝ) (p : ℕ) : Submodule ℂ G where
  carrier := {A | ∀ u, Tendsto (fun a => gramTest (concentrationCoeffs s K p a) u A)
    (atTop.curry atTop) (𝓝 0)}
  zero_mem' := by intro u; simp [gramTest]; exact tendsto_const_nhds
  add_mem' := by
    intro A B hA hB u
    simpa only [gramTest, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_zero] using (hA u).add (hB u)
  smul_mem' := by
    intro r A hA u
    have he (c : Y →₀ ℂ) : gramTest c u (r • A) = r * gramTest c u A := by
      simp only [gramTest, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [he]
    simpa only [mul_zero] using (hA u).const_mul r

variable {s : Fin b → ℂ} {K : ℝ} {p : ℕ}

theorem mem_concentrationGram {A : G} : A ∈ concentrationGram s K p ↔
    ∀ u, Tendsto (fun a => gramTest (concentrationCoeffs s K p a) u A)
      (atTop.curry atTop) (𝓝 0) := Iff.rfl

theorem concentrationGram_translate {A : G} (h : A ∈ concentrationGram s K p) (t : Y) :
    (fun y z => A y (z + t)) ∈ concentrationGram s K p := by
  rw [mem_concentrationGram] at h ⊢
  intro u
  simpa only [gramTest, add_assoc] using h (u + t)

theorem not_mem_concentrationGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : Y → E} (w : E) (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s) :
    (fun y z => ⟪v y, v z⟫_ℂ) ∉ concentrationGram s K p := by
  intro h
  let V := fun a => let c := concentrationCoeffs s K p a; ∑ y ∈ c.support, c y • v y
  have hv (a : ℝ × ℕ) : ⟪w, V a⟫_ℂ = 1 := by
    have he := concentrationCoeffs_eq s K p a s
    rw [heightConcentration_average_self (Nat.succ_ne_zero _), one_pow] at he
    simpa only [V, inner_sum, inner_smul_right, hp, heightTranslateSum] using he
  have htest (a : ℝ × ℕ) : ‖gramTest (concentrationCoeffs s K p a) 0
      (fun y z => ⟪v y, v z⟫_ℂ)‖ = ‖V a‖ ^ 2 := by
    rw [show ‖V a‖ ^ 2 = ‖⟪V a, V a⟫_ℂ‖ by simp [inner_self_eq_norm_sq_to_K]]
    unfold V
    rw [sum_inner]
    simp only [gramTest, add_zero, inner_sum, inner_smul_left,
      inner_smul_right, mul_left_comm]
  have ht := ((mem_concentrationGram.mp h 0).norm.const_mul (‖w‖ ^ 2))
  simp only [htest, norm_zero, mul_zero] at ht
  obtain ⟨T, hT⟩ := (eventually_curry_iff.mp (ht.eventually (gt_mem_nhds one_pos))).exists
  obtain ⟨n, hn⟩ := hT.exists
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) w (V (T,n))) 2
  exact hn.not_ge (by simpa only [hv, norm_one, one_pow, mul_pow] using hh)

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

theorem gramTest_planeEntry_le (x : D.Centre) (τ : W) {H : E → ℂ} (hH : Integrable H)
    (c : Y →₀ ℂ) (u : Y) :
    ‖gramTest c u (D.planeEntry x τ H)‖ ≤ ∫ v, ‖H v‖ *
      (‖heightTranslateSum c.support c (D.planeParameter x v)‖ *
       ‖heightTranslateSum c.support c (reflectedHeight (D.planeParameter x v) ∘ τ)‖ *
       ‖heightShiftCharacter u (reflectedHeight (D.planeParameter x v) ∘ τ)‖) := by
  let f (y t : Y) (v : E) := c y * (conj (c t) * (H v *
    weylHeightTest τ y (t + u) (D.planeParameter x v)))
  have hf (y t : Y) : Integrable (f y t) := by
    have hc := (weylHeightTest_differentiable τ y (t + u)).continuous.comp (D.continuous_planeParameter x)
    have hi := hH.mul_bdd (c := ‖weylHeightTest τ y (t + u) (D.planeParameter x 0)‖)
      hc.aestronglyMeasurable (Eventually.of_forall fun v => (norm_weylHeightTest_eq τ y (t + u)
        (fun i => by simp [planeParameter, intervalArray])).le)
    exact (hi.const_mul _).const_mul _
  have he : gramTest c u (D.planeEntry x τ H) =
      conj (∫ v, ∑ y ∈ c.support, ∑ t ∈ c.support, f y t v) := by
    rw [gramTest, integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun t _ => hf y t), map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ (fun t _ => hf y t)]
    simp only [planeEntry, f, integral_const_mul, map_sum, map_mul, starRingEnd_self_apply]
  rw [he, Complex.norm_conj]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards with v
  let z := D.planeParameter x v
  have he' : conj (∑ y ∈ c.support, ∑ t ∈ c.support, f y t v) = conj (H v) *
      (conj (heightTranslateSum c.support c z) * heightTranslateSum c.support c (reflectedHeight z ∘ τ) *
        heightShiftCharacter u (reflectedHeight z ∘ τ)) := by
    simp only [f, heightTranslateSum, z, map_sum, map_mul, starRingEnd_self_apply,
      weylHeightTest_conj, heightShiftCharacter_add, Pi.mul_apply, Finset.sum_mul,
      Finset.mul_sum, reflectedHeight, Function.comp_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← Complex.norm_conj (∑ y ∈ c.support, ∑ t ∈ c.support, f y t v), he']
  simp only [norm_mul, Complex.norm_conj, z]

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
