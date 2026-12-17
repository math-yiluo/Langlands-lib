import Langlands.Covering.KazhdanPatterson.KPSignedSatakeComparison

/-! # Separating discrete and continuous word moments -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory _root_.Topology
open scoped ComplexConjugate Classical

variable {I W X : Type*} [MeasurableSpace X]

/-- For every word, including the empty one, a discrete series converges to
an absolutely integrable spectral integral. -/
def KPMixedWordMoments (μ : Measure X) (z : I → W → ℂ) (u : X → W → ℂ)
    (c : I → ℂ) (d : X → ℂ) : Prop :=
  ∀ l : List W, Integrable (fun x => d x * (l.map (u x)).prod) μ ∧
    HasSum (fun i => c i * (l.map (z i)).prod) (∫ x, d x * (l.map (u x)).prod ∂μ)

namespace KPMixedWordMoments

variable {μ : Measure X} {z : I → W → ℂ} {u : X → W → ℂ} {c : I → ℂ} {d : X → ℂ}

/-- Polynomial tests can be inserted on both sides while retaining all word identities. -/
theorem mul (h : KPMixedWordMoments μ z u c d) {f : (W → ℂ) → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ (Set.range fun w (v : W → ℂ) => v w)) :
    KPMixedWordMoments μ z u (fun i => c i * f (z i)) (fun x => d x * f (u x)) := by
  induction hf using Algebra.adjoin_induction generalizing c d with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    intro l
    simpa [mul_assoc] using h (w :: l)
  | algebraMap a =>
    intro l
    change Integrable (fun x => d x * a * (l.map (u x)).prod) μ ∧
      HasSum (fun i => c i * a * (l.map (z i)).prod) (∫ x, d x * a * (l.map (u x)).prod ∂μ)
    simp only [mul_right_comm _ a, integral_mul_const]
    exact ⟨(h l).1.mul_const a, (h l).2.mul_right a⟩
  | add p q _ _ hp hq =>
    intro l
    obtain ⟨ip, sp⟩ := hp h l
    obtain ⟨iq, sq⟩ := hq h l
    simp only [Pi.add_apply, mul_add, add_mul, integral_add ip iq]
    exact ⟨ip.add iq, sp.add sq⟩
  | mul p q _ _ hp hq =>
    simpa only [Pi.mul_apply, mul_assoc] using hq (hp h)

/-- A polynomial bounded by one on the specified locus, equal to one exactly
on a chosen fibre and strictly smaller in norm elsewhere. -/
private theorem peak (T : Finset W) (a : W → ℂ) (R : W → ℝ) (σ : W → W) :
    ∃ p ∈ Algebra.adjoin ℂ (Set.range fun w (v : W → ℂ) => v w),
      ∀ v : W → ℂ, (∀ w ∈ T, ‖v w‖ ≤ R w ∧ v (σ w) = conj (v w)) →
        ‖p v‖ ≤ 1 ∧ ((∀ w ∈ T, v w = a w) → p v = 1) ∧
        (¬(∀ w ∈ T, v w = a w) → ‖p v‖ < 1) := by
  let A := Algebra.adjoin ℂ (Set.range fun w (v : W → ℂ) => v w)
  let B : ℝ := 1 + ∑ w ∈ T, (R w + ‖a w‖) ^ 2
  have hB : 0 < B := by unfold B; positivity
  let s (w : W) (v : W → ℂ) := (v w - a w) * (v (σ w) - conj (a w))
  have hs (w : W) : s w ∈ A := by
    have hvar (j : W) : (fun v : W → ℂ => v j) ∈ A := Algebra.subset_adjoin ⟨j, rfl⟩
    exact A.mul_mem (A.sub_mem (hvar w) (A.algebraMap_mem (a w)))
      (A.sub_mem (hvar (σ w)) (A.algebraMap_mem (conj (a w))))
  refine ⟨1 - algebraMap ℂ ((W → ℂ) → ℂ) (B : ℂ)⁻¹ * ∑ w ∈ T, s w,
    A.sub_mem A.one_mem (A.mul_mem (A.algebraMap_mem _) (A.sum_mem (fun w _ => hs w))), ?_⟩
  intro v hv
  let D : ℝ := ∑ w ∈ T, ‖v w - a w‖ ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hDB : D ≤ B := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.sum_le_sum fun w hw => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (hv w hw).1 _)) _
  have hzero : D = 0 ↔ ∀ w ∈ T, v w = a w := by
    unfold D
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)]
    simp [sub_eq_zero]
  have he : (∑ w ∈ T, s w) v = (D : ℂ) := by
    rw [Finset.sum_apply, show (D : ℂ) = ∑ w ∈ T, ((‖v w - a w‖ ^ 2 : ℝ) : ℂ) from
      Complex.ofReal_sum _ _]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold s
    rw [(hv w hw).2, ← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ‖(1 : ℂ) - (B : ℂ)⁻¹ * (∑ w ∈ T, s w) v‖ ≤ 1 ∧ _
  simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, he]
  have hr : 0 ≤ 1 - B⁻¹ * D := sub_nonneg.mpr ((inv_mul_le_iff₀ hB).mpr (by simpa using hDB))
  have hn : ‖(1 : ℂ) - (B : ℂ)⁻¹ * (D : ℂ)‖ = 1 - B⁻¹ * D := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg hr]
  rw [hn]
  refine ⟨sub_le_self _ (mul_nonneg (inv_nonneg.mpr hB.le) hD), fun h => ?_, fun h => ?_⟩
  · simp [hzero.mpr h]
  · exact sub_lt_self _ (mul_pos (inv_pos.mpr hB) (hD.lt_of_ne (Ne.symm (mt hzero.mp h))))

private theorem norm_mul_pow_le {p : ℂ} (hp : ‖p‖ ≤ 1) (a : ℂ) (k : ℕ) :
    ‖a * p ^ k‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)

/-- The discrete sum on a finite joint fibre vanishes if almost every
integrated parameter of nonzero weight misses that fibre. -/
theorem fibre (h : KPMixedWordMoments μ z u c d) (T : Finset W) (R : W → ℝ) (σ : W → W)
    (hz : ∀ i, ∀ w ∈ T, ‖z i w‖ ≤ R w ∧ z i (σ w) = conj (z i w))
    (hu : ∀ᵐ x ∂μ, ∀ w ∈ T, ‖u x w‖ ≤ R w ∧ u x (σ w) = conj (u x w))
    (a : W → ℂ) (ha : ∀ᵐ x ∂μ, d x ≠ 0 → ¬∀ w ∈ T, u x w = a w) (l : List W) :
    ∑' i : {i // ∀ w ∈ T, z i w = a w}, c i.val * (l.map (z i.val)).prod = 0 := by
  obtain ⟨p, hp, hb⟩ := peak T a R σ
  let C (i : I) := c i * (l.map (z i)).prod
  let D (x : X) := d x * (l.map (u x)).prod
  let S := {i | ∀ w ∈ T, z i w = a w}
  have H (k : ℕ) : Integrable (fun x => D x * p (u x) ^ k) μ ∧
      HasSum (fun i => C i * p (z i) ^ k) (∫ x, D x * p (u x) ^ k ∂μ) := by
    let A := Algebra.adjoin ℂ (Set.range fun w (v : W → ℂ) => v w)
    simpa only [C, D, Pi.pow_apply, mul_right_comm _ (_ ^ k)] using h.mul (A.pow_mem hp k) l
  have t (i : I) : Tendsto (fun k : ℕ => C i * p (z i) ^ k) atTop (𝓝 (S.indicator C i)) := by
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi]
      simp [(hb _ (hz i)).2.1 hi]
    rw [Set.indicator_of_notMem hi]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((hb _ (hz i)).2.2 hi)).const_mul (C i)
  have hs : Summable C := (h l).2.summable
  have ts := tendsto_tsum_of_dominated_convergence hs.norm t
    (Eventually.of_forall fun k i => norm_mul_pow_le (hb _ (hz i)).1 (C i) k)
  have ti : Tendsto (fun k : ℕ => ∫ x, D x * p (u x) ^ k ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun k => (H k).1.aestronglyMeasurable) (h l).1.norm ?_ ?_
    · intro k
      filter_upwards [hu] with x hx
      exact norm_mul_pow_le (hb _ hx).1 _ _
    · filter_upwards [hu, ha] with x hx hax
      by_cases hd : d x = 0
      · simp [D, hd]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((hb _ hx).2.2 (hax hd))).const_mul (D x)
  simp_rw [fun k => (H k).2.tsum_eq] at ts
  change ∑' i : S, C i.val = 0
  rw [tsum_subtype S C]
  exact tendsto_nhds_unique ts (by simpa using ti)

/-- A diffuse remainder at one finite set of letters forces zero discrete
moments on the full alphabet. Diffuseness is needed only at values actually
attained on the discrete side. -/
theorem hasSum_zero (h : KPMixedWordMoments μ z u c d) (T : Finset W) (R : W → ℝ)
    (σ : W → W) (hz : ∀ i, ∀ w ∈ T, ‖z i w‖ ≤ R w ∧ z i (σ w) = conj (z i w))
    (hu : ∀ᵐ x ∂μ, ∀ w ∈ T, ‖u x w‖ ≤ R w ∧ u x (σ w) = conj (u x w))
    (ha : ∀ i, ∀ᵐ x ∂μ, d x ≠ 0 → ¬∀ w ∈ T, u x w = z i w) (l : List W) :
    HasSum (fun i => c i * (l.map (z i)).prod) 0 := by
  let g (i : I) (w : T) := z i w.val
  let C (i : I) := c i * (l.map (z i)).prod
  have hzero (y : T → ℂ) : ∑' i : ↥(g ⁻¹' {y}), C i.val = 0 := by
    by_cases hy : y ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hy
      have he : g ⁻¹' {g j} = {i | ∀ w ∈ T, z i w = z j w} := by
        ext i
        change g i = g j ↔ _
        exact ⟨fun h w hw => congrFun h ⟨w, hw⟩, fun h => funext fun w => h w.val w.property⟩
      rw [he]
      exact h.fibre T R σ hz hu (z j) (ha j) l
    have he : g ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => hy ⟨i, hi⟩
    rw [he]
    simp
  have hs := (h l).2
  have hg := hs.tsum_fiberwise g
  have hi : (∫ x, d x * (l.map (u x)).prod ∂μ) = 0 := by
    refine hg.unique ?_
    change HasSum (fun y => ∑' i : ↥(g ⁻¹' {y}), C i.val) 0
    simp_rw [hzero]
    exact _root_.hasSum_zero
  rwa [hi] at hs

end KPMixedWordMoments
end Langlands.KazhdanPatterson
