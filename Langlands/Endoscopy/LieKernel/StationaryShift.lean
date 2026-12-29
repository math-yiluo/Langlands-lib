import Langlands.Endoscopy.LieKernel.StationaryCancellation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Small translations for cancellation away from the critical set -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open MeasureTheory Set Metric Filter
open scoped Topology

variable {F V : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V] [NormedSpace F V]

section Dual

variable [CompleteSpace F] [FiniteDimensional F V]

/-- A direction detecting any nonzero gradient, with uniform control of its size. -/
theorem shift_bound {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (c : F) : ∃ D : ℝ, 0 < D ∧ ∀ a : F, a ≠ 0 → ∀ w : V, w ≠ 0 →
      ∃ t : V, a * B t w = c ∧ ‖a‖ * ‖w‖ * ‖t‖ ≤ D := by
  let e : V ≃L[F] (V →L[F] F) :=
    ((B.toDual hn).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let C := max ‖e.symm.toContinuousLinearMap‖ 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2 * C * ‖c‖ + 1, by positivity, ?_⟩
  intro a ha w hw
  have h : ‖w‖ ≤ C * ‖e w‖ := calc
    _ = ‖e.symm (e w)‖ := by rw [e.symm_apply_apply]
    _ ≤ _ := (e.symm.toContinuousLinearMap.le_opNorm (e w)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hw' : 0 < ‖e w‖ := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hw)
  obtain ⟨v, hv⟩ := (e w).exists_mul_lt_of_lt_opNorm (half_pos hw').le (half_lt_self hw')
  change ‖e w‖ / 2 * ‖v‖ < ‖B w v‖ at hv
  have hb : 0 < ‖B w v‖ := lt_of_le_of_lt (by positivity) hv
  refine ⟨(c / (a * B w v)) • v, ?_, ?_⟩
  · rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, hs.eq v w]
    have hb' := norm_pos_iff.mp hb
    field_simp
  · rw [norm_smul, norm_div, norm_mul]
    have ha' := norm_pos_iff.mpr ha
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le_one' ℝ) : 2 * C * ‖c‖ ≤ _)
    have hh : ‖w‖ * ‖v‖ ≤ 2 * C * ‖B w v‖ := calc
      _ ≤ C * ‖e w‖ * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = 2 * C * (‖e w‖ / 2 * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv.le (by positivity)
    calc
      _ = (‖w‖ * ‖v‖) * ‖c‖ / ‖B w v‖ := by field_simp
      _ ≤ (2 * C * ‖B w v‖) * ‖c‖ / ‖B w v‖ := by gcongr
      _ = _ := by field_simp

end Dual

variable [IsUltrametricDist V]

theorem norm_eq_of_close {x y : V} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  calc
    _ = ‖x - y + y‖ := by rw [sub_add_cancel]
    _ = _ := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {j : X → V}

/-- An orbit displacement controlled relatively by `k < 1` preserves the norm. -/
theorem norm_move {x y : V} {k : ℝ} (hk : k < 1) (h : ‖x - y‖ ≤ k * ‖y‖) : ‖x‖ = ‖y‖ := by
  by_cases hy : y = 0
  · subst y
    rw [sub_zero, norm_zero, mul_zero] at h
    rw [norm_zero]
    exact h.antisymm (norm_nonneg _)
  exact norm_eq_of_close (h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) hk))

omit [MeasurableSpace X] in
/-- A small relative displacement keeps the whole pulled-back ball invariant. -/
theorem stable_ball (T : X → X) {k : ℝ} (hk : k < 1)
    (hT : ∀ q, ‖j (T q) - j q‖ ≤ k * ‖j q‖) (v : V) (r : ℝ)
    (hr : r < ‖v‖) (hkr : k * ‖v‖ ≤ r) :
    T ⁻¹' (j ⁻¹' closedBall v r) = j ⁻¹' closedBall v r := by
  ext q
  change j (T q) ∈ closedBall v r ↔ j q ∈ closedBall v r
  have h : ‖j q‖ = ‖v‖ → (j (T q) ∈ closedBall v r ↔ j q ∈ closedBall v r) := by
    intro hq
    have hh : j (T q) ∈ closedBall (j q) r := by
      rw [mem_closedBall, dist_eq_norm]
      exact (hT q).trans (by rwa [hq])
    constructor
    · intro h'
      rw [IsUltrametricDist.closedBall_eq_of_mem h', ← IsUltrametricDist.closedBall_eq_of_mem hh]
      exact mem_closedBall_self ((dist_nonneg.trans (mem_closedBall.mp hh)))
    · intro h'
      rwa [IsUltrametricDist.closedBall_eq_of_mem h']
  constructor
  · intro hq
    have hq' := mem_closedBall.mp hq
    rw [dist_eq_norm] at hq'
    exact (h ((norm_move hk (hT q)).symm.trans (norm_eq_of_close (hq'.trans_lt hr)))).mp hq
  · intro hq
    have hq' := mem_closedBall.mp hq
    rw [dist_eq_norm] at hq'
    exact (h (norm_eq_of_close (hq'.trans_lt hr))).mpr hq

private theorem shift_size {a D d w v k : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (hv : 0 ≤ v) (hk : a * w * k ≤ D) (h : D / d * v < a * w ^ 2) :
    k * v < d * w := by
  apply lt_of_mul_lt_mul_left _ (mul_pos ha hw).le
  calc
    _ = a * w * k * v := by ring
    _ ≤ D * v := mul_le_mul_of_nonneg_right hk hv
    _ = d * (D / d * v) := by field_simp
    _ < d * (a * w ^ 2) := by gcongr
    _ = _ := by ring

variable [IsUltrametricDist F]

/-- Compare a phase increment with its derivative at the centre of a ball. -/
private theorem phase_bound {a b c : F} {D d M k v w : ℝ}
    (hd : 0 < d) (hM : 0 < M) (hk : 0 ≤ k) (hs : ‖a‖ * w * k ≤ D)
    (hmove : k * v < d * w) (hq : ‖b‖ ≤ M * k ^ 2 * v)
    (hl : ‖c‖ ≤ M * k * (d * w)) : ‖a * (b + c)‖ ≤ M * d * D := by
  have hq' : ‖b‖ ≤ M * k * (d * w) := hq.trans (by
    rw [show M * k ^ 2 * v = M * k * (k * v) by ring]
    exact mul_le_mul_of_nonneg_left hmove.le (mul_nonneg hM.le hk))
  rw [norm_mul]
  calc
    _ ≤ ‖a‖ * (M * k * (d * w)) :=
      mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq' hl))
        (norm_nonneg _)
    _ = M * d * (‖a‖ * w * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_pos hM hd).le

/-- Away from small gradients, a single translation detects the phase everywhere
on the ball of radius `d` times the gradient norm. -/
theorem cancel_ball [CompleteSpace F] [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
    (hj : Measurable j) (ψ : AddChar F ℂ) (hψ : ∃ c, ψ c ≠ 1)
    (hop : ∀ᶠ b in 𝓝 (0 : F), ψ b = 1)
    (B : LinearMap.BilinForm F V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (δ : V → V) (ℓ : V → F)
    (T : V → X ≃ᵐ X) (hT : ∀ t, ν.map (T t) = ν)
    (M : ℝ) (hM : 0 < M) (hδ : ∀ v, ‖δ v‖ ≤ M * ‖v‖)
    (hB : ∀ t u v, ‖B t (δ u) - B t (δ v)‖ ≤ M * ‖t‖ * ‖u - v‖)
    (he : ∀ᶠ t in 𝓝 (0 : V), ∀ q, ‖j (T t q) - j q‖ ≤ ‖t‖ * ‖j q‖ ∧
      ‖ℓ (j (T t q)) - ℓ (j q) - B t (δ (j q))‖ ≤ M * ‖t‖ ^ 2 * ‖j q‖) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧
      ∀ (a : F), a ≠ 0 → ∀ (p : X), C * ‖j p‖ < ‖a‖ * ‖δ (j p)‖ ^ 2 →
      ∀ A : V → ℂ, (∀ u v, ‖u‖ = ‖v‖ → A u = A v) →
      (∫ q in j ⁻¹' closedBall (j p) (d * ‖δ (j p)‖), A (j q) * ψ (a * ℓ (j q)) ∂ν) = 0 := by
  obtain ⟨c, hc⟩ := hψ
  obtain ⟨D, hD, ht⟩ := shift_bound hs hn c
  obtain ⟨ε, hε, hεψ⟩ := Metric.eventually_nhds_iff.mp hop
  obtain ⟨η, hη, hηT⟩ := Metric.eventually_nhds_iff.mp he
  have hsmall : ∀ᶠ d : ℝ in 𝓝 0, d * M < min 1 η ∧ M * d * D < ε := by
    have h₁ : Continuous (fun d : ℝ => d * M) := continuous_id.mul continuous_const
    have h₂ : Continuous (fun d : ℝ => M * d * D) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact ((h₁.tendsto 0).eventually (gt_mem_nhds (by simpa using lt_min zero_lt_one hη))).and
      ((h₂.tendsto 0).eventually (gt_mem_nhds (by simpa using hε)))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hsmall' hd
  change 0 < d at hd
  obtain ⟨h1, h2⟩ := hsmall'
  refine ⟨D / d, div_pos hD hd, ?_⟩
  intro a ha p hp A hA
  have hw : 0 < ‖δ (j p)‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _), zero_pow (by decide : 2 ≠ 0), mul_zero] at hp
    exact (not_lt_of_ge (by positivity)) hp
  have hv : 0 < ‖j p‖ := pos_of_mul_pos_right (hw.trans_le (hδ _)) hM.le
  obtain ⟨t, htc, htb⟩ := ht a ha _ (norm_pos_iff.mp hw)
  have hmove := shift_size (norm_pos_iff.mpr ha) hd hw (norm_nonneg _) htb hp
  have hr : d * ‖δ (j p)‖ ≤ d * M * ‖j p‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hδ _) hd.le
  have hr' := hr.trans_lt (mul_lt_of_lt_one_left hv (lt_min_iff.mp h1).1)
  have hts := (lt_of_mul_lt_mul_right (hmove.trans_le hr) hv.le).trans h1
  have ht1 := (lt_min_iff.mp hts).1
  have hE := hηT (show dist t 0 < η by rw [dist_zero_right]; exact (lt_min_iff.mp hts).2)
  refine cancel_translation (T t) (hT t) (measurableSet_closedBall.preimage hj)
    (stable_ball (T t) ht1 (fun q => (hE q).1) _ _ hr' hmove.le) hc ?_
  intro q hq
  change j q ∈ closedBall (j p) _ at hq
  rw [mem_closedBall, dist_eq_norm] at hq
  have hvq := norm_eq_of_close (hq.trans_lt hr')
  have hlin := (hB t (j q) (j p)).trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hquad := (hE q).2
  rw [hvq] at hquad
  have hbound := phase_bound hd hM (norm_nonneg _) htb hmove hquad hlin
  have hval : ψ (a * ℓ (j (T t q)) - (c + a * ℓ (j q))) = 1 := by
    apply hεψ
    rw [dist_zero_right, ← htc, show a * ℓ (j (T t q)) - (a * B t (δ (j p)) + a * ℓ (j q)) =
      a * ((ℓ (j (T t q)) - ℓ (j q) - B t (δ (j q))) + (B t (δ (j q)) - B t (δ (j p)))) by ring]
    exact hbound.trans_lt h2
  have hψeq := congrArg (fun b => b * ψ (c + a * ℓ (j q))) hval
  change ψ _ * ψ _ = 1 * ψ _ at hψeq
  rw [← AddChar.map_add_eq_mul, sub_add_cancel, one_mul, AddChar.map_add_eq_mul] at hψeq
  rw [hA _ _ (norm_move ht1 (hE q).1), hψeq, mul_left_comm]

variable [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]

omit [IsUltrametricDist F] in
/-- A ratio bound outside a bounded region suffices to localize a large frequency
integral to the set where the gradient is at most `r`. -/
theorem localize_gradient (hj : Continuous j) (δ : V →L[F] V)
    {σ K : ℝ} (hσ : 0 < σ) (_hK : 0 < K)
    (hb : ∀ p, ‖δ (j p)‖ ^ 2 ≤ σ * ‖j p‖ → ‖j p‖ ≤ K)
    (f : F → V → ℂ)
    (hc : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧
      ∀ (a : F), a ≠ 0 → ∀ (p : X), C * ‖j p‖ < ‖a‖ * ‖δ (j p)‖ ^ 2 →
      ∀ A : V → ℂ, (∀ u v, ‖u‖ = ‖v‖ → A u = A v) →
      (∫ q in j ⁻¹' closedBall (j p) (d * ‖δ (j p)‖), A (j q) * f a (j q) ∂ν) = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ (a : F) (r : ℝ), R ≤ ‖a‖ → 0 < r → R ≤ ‖a‖ * r ^ 2 →
      ∀ A : V → ℂ, (∀ u v, ‖u‖ = ‖v‖ → A u = A v) →
      Integrable (fun q => A (j q) * f a (j q)) ν →
      (∫ q, A (j q) * f a (j q) ∂ν) =
        ∫ q in {q | ‖δ (j q)‖ ≤ r}, A (j q) * f a (j q) ∂ν := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝 0, ‖δ‖ * d < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simp))
  obtain ⟨d, ⟨C, hC, hc'⟩, hδ, hd⟩ :=
    (hc.and ((hsmall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  change 0 < d at hd
  refine ⟨max (C / σ) (C * K), lt_max_of_lt_left (div_pos hC hσ), ?_⟩
  intro a r ha hr har A hA hi
  have ha' := (div_pos hC hσ).trans_le (le_trans (le_max_left _ _) ha)
  apply localize hj hi _ (measurableSet_le
    (δ.continuous.comp hj).norm.measurable measurable_const) (fun p => d * ‖δ (j p)‖)
  · intro p hp
    exact mul_pos hd (hr.trans (lt_of_not_ge hp))
  · intro p hp q hq
    have hp' : r < ‖δ (j p)‖ := lt_of_not_ge hp
    have he : ‖δ (j q)‖ = ‖δ (j p)‖ := by
      apply norm_eq_of_close
      rw [← map_sub]
      rw [dist_eq_norm] at hq
      refine (δ.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans_lt ?_)
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (hr.trans hp') hδ
    change ¬ ‖δ (j q)‖ ≤ r ∧ d * ‖δ (j q)‖ = _
    rw [he]
    exact ⟨hp, rfl⟩
  · intro p hp
    have hp' : r < ‖δ (j p)‖ := lt_of_not_ge hp
    refine hc' a (norm_pos_iff.mp ha') p ?_ A hA
    by_cases h : ‖δ (j p)‖ ^ 2 ≤ σ * ‖j p‖
    · calc
        _ ≤ C * K := mul_le_mul_of_nonneg_left (hb p h) hC.le
        _ ≤ ‖a‖ * r ^ 2 := (le_max_right _ _).trans har
        _ < _ := by gcongr
    · calc
        _ ≤ ‖a‖ * σ * ‖j p‖ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).mp ((le_max_left _ _).trans ha))
            (norm_nonneg _)
        _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left (lt_of_not_ge h) ha'

end Langlands.Endoscopy.LieKernel.Stationary
