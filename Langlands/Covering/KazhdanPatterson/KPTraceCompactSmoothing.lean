import Langlands.Covering.KazhdanPatterson.KPTraceFiniteTypeCompression

/-! # Smoothing by a finite span of compact translates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
  (f : G → ℂ) (τ : G ≃ₜ G) (K D P : Subgroup G) [Fintype D] (A : Set G)

/-- Symmetry relative to a subgroup `K`, a finite subgroup `D` of `K`,
and a support subgroup `P`. Translation along `K` reduces to `D`, with
inversion realized by conjugation on the terms needed over `P`. -/
structure KPTraceCompactSymmetry : Prop where
  reverse : ∀ x y, τ (x * y) = τ y * τ x
  involutive : Function.Involutive τ
  fixed : ∀ x, f (τ x) = f x
  support : ∀ x, f x ≠ 0 → x ∈ P
  factor : ∀ g : G, ∃ k ∈ K, ∃ a ∈ A, ∃ l ∈ K, g = k * a * l ∧ (g ∈ P → k * l ∈ P)
  le : D ≤ K
  diagonal : ∀ a ∈ A, ∀ d : D, Commute (d : G) a
  pos : A ⊆ P
  symm : ∀ a ∈ A, τ a = a
  inv : ∀ k ∈ K, τ k = k⁻¹
  central : ∀ k ∈ K, ∀ x, f (k * x) = f (x * k)
  expansion : ∀ k ∈ K, ∃ t : D → ℂ, (∀ x, f (k⁻¹ * x) = ∑ d : D, t d * f (d.val⁻¹ * x)) ∧
    (k ∈ P → ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹)

namespace KPTraceCompactSymmetry
variable {f τ K D P A} (h : KPTraceCompactSymmetry f τ K D P A)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H)

section Algebraic
omit [CompleteSpace H]

private def avg (D : Subgroup G) [Fintype D] (Y : H →L[ℂ] H) :=
  ∑ d : D, π d.val * Y * π d.val⁻¹

section
omit [TopologicalSpace G]

private theorem avg_fixed (Y : H →L[ℂ] H) (hY : ∀ d : D, π d.val * Y = Y * π d.val) :
    avg π D Y = (Fintype.card D : ℂ) • Y := by
  have hd (d : D) : π d.val * Y * π d.val⁻¹ = Y := by
    rw [hY, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simp only [avg, hd, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

private theorem avg_conj (Y : H →L[ℂ] H) (e : D) :
    avg π D (π e.val * Y * π e.val⁻¹) = avg π D Y := by
  apply Fintype.sum_equiv (Equiv.mulRight e)
  intro d
  change _ = π (d.val * e.val) * Y * π (d.val * e.val)⁻¹
  simp only [mul_inv_rev, map_mul, mul_assoc]

private theorem avg_sum (t : D → ℂ) (Y : D → H →L[ℂ] H) :
    avg π D (∑ d, t d • Y d) = ∑ d, t d • avg π D (Y d) := by
  simp only [avg, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_comm

private theorem avg_expansion {k l : G} {a : G} (ha : a ∈ A)
    (ht : KPTraceFiniteType π T K D A) (t : D → ℂ)
    (hk : π k * T = ∑ d : D, t d • (π d.val * T))
    (hl : π l * T = ∑ d : D, t d • (π d.val⁻¹ * T))
    (ht' : ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹) :
    avg π D (π k * (T * π a * T)) = avg π D (π l * (T * π a * T)) := by
  have he (d : D) (hd : t d ≠ 0) :
      avg π D (π d.val * (T * π a * T)) = avg π D (π d.val⁻¹ * (T * π a * T)) := by
    obtain ⟨e, he⟩ := ht' d hd
    rw [← avg_conj π (π d.val * (T * π a * T)) e,
      show d.val⁻¹ = e.val * d.val * e.val⁻¹ from congrArg Subtype.val he,
      map_mul, map_mul, mul_assoc _ (π e.val⁻¹) (T * π a * T),
      ht.commute ha (K.inv_mem (ht.le e.property))]
    simp only [mul_assoc]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc (π l), ← mul_assoc (π l) T, hk, hl]
  simp only [Finset.sum_mul, smul_mul_assoc, avg_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : t d = 0
  · simp [hd]
  · simpa only [mul_assoc] using congrArg (t d • ·) (he d hd)

end

include h in
private theorem avg_reverse (ht : KPTraceFiniteType π T K D A)
    (hexp : ∀ k ∈ K, ∃ t : D → ℂ, (π k * T = ∑ d : D, t d • (π d.val * T)) ∧
      (π k⁻¹ * T = ∑ d : D, t d • (π d.val⁻¹ * T)) ∧
      (k ∈ P → ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹))
    (g : G) (hg : g ∈ P) :
    avg π D (T * π g * T) = avg π D (T * π (τ g) * T) := by
  obtain ⟨k, hk, a, ha, l, hl, rfl, hkl⟩ := h.factor g
  obtain ⟨t, he, he', ht'⟩ := hexp (k * l) (K.mul_mem hk hl)
  rw [h.reverse, h.reverse, h.inv _ hk, h.inv _ hl, h.symm _ ha, ← mul_assoc l⁻¹,
    ht.compression ha hk hl, ht.compression ha (K.inv_mem hl) (K.inv_mem hk), ← mul_inv_rev]
  exact avg_expansion π T ha ht t he he' (ht' (hkl hg))

end Algebraic

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  (hf : Integrable f μ) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
  (ht : ∀ x, T x = ∫ g, f g • π g x ∂μ)

include hf hn hm ht in
private theorem left_translate (k : G) (x : H) :
    (π k * T) x = ∫ y, f (k⁻¹ * y) • π y x ∂μ := by
  change π k (T x) = _
  rw [ht, ← (π k).integral_comp_comm (isometricActionIntegrand_integrable μ π hn hm f hf x),
    ← integral_mul_left_eq_self (μ := μ) (fun y => f (k⁻¹ * y) • π y x) k]
  simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]

include hf hn hm ht in
private theorem expansion_integral (k : G) (j : D → G) (t : D → ℂ)
    (he : ∀ y, f (k⁻¹ * y) = ∑ d, t d * f ((j d)⁻¹ * y)) :
    π k * T = ∑ d, t d • (π (j d) * T) := by
  ext1 x
  have hint (d : D) (_ : d ∈ Finset.univ) :
      Integrable (fun y => t d • f ((j d)⁻¹ * y) • π y x) μ :=
    (isometricActionIntegrand_integrable μ π hn hm _ ((measurePreserving_mul_left μ
      (j d)⁻¹).integrable_comp_of_integrable hf) x).smul _
  simp only [_root_.sum_apply, _root_.smul_apply, left_translate π T μ hf hn hm ht, he, Finset.sum_smul,
    mul_smul]
  rw [integral_finsetSum _ hint]
  simp only [integral_smul]

include h hf hn hm ht in
variable [μ.IsMulRightInvariant] in
private theorem finite_type :
    KPTraceFiniteType π T K D A ∧
    ∀ k ∈ K, ∃ t : D → ℂ, (π k * T = ∑ d : D, t d • (π d.val * T)) ∧
      (π k⁻¹ * T = ∑ d : D, t d • (π d.val⁻¹ * T)) ∧
      (k ∈ P → ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹) := by
  have he (k : G) (hk : k ∈ K) : ∃ t : D → ℂ, (π k * T = ∑ d : D, t d • (π d.val * T)) ∧
      (π k⁻¹ * T = ∑ d : D, t d • (π d.val⁻¹ * T)) ∧
      (k ∈ P → ∀ d : D, t d ≠ 0 → ∃ e : D, d⁻¹ = e * d * e⁻¹) := by
    obtain ⟨t, hsum, hconj⟩ := h.expansion k hk
    refine ⟨t, expansion_integral π T μ hf hn hm ht k Subtype.val t hsum,
      expansion_integral π T μ hf hn hm ht _ (fun d => d.val⁻¹) t ?_, hconj⟩
    intro y
    have e (l : G) (hl : l ∈ K) : f (l⁻¹ * τ y) = f (l⁻¹⁻¹ * y) := by
      rw [← h.fixed (l⁻¹ * τ y), h.reverse, h.involutive, h.inv _ (K.inv_mem hl),
        inv_inv, h.central _ hl]
    simpa only [e k hk, e _ (h.le (Subtype.property _))] using hsum (τ y)
  refine ⟨⟨?_, h.le, h.diagonal, ?_, ?_⟩, he⟩
  · intro g
    obtain ⟨k, hk, a, ha, l, hl, eg, -⟩ := h.factor g
    exact ⟨k, hk, a, ha, l, hl, eg⟩
  · intro k hk
    ext1 x
    rw [left_translate π T μ hf hn hm ht]
    change _ = T (π k x)
    rw [ht, ← integral_mul_right_eq_self (μ := μ) (fun y => f (k⁻¹ * y) • π y x) k]
    simp only [h.central _ (K.inv_mem hk), mul_inv_cancel_right, map_mul, mul_apply_eq_comp]
  · intro k hk
    obtain ⟨t, ht, -⟩ := he k hk
    exact ⟨t, ht⟩

include hf hn hm ht in
omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
private theorem avg_integral (g k : G) (x : H) :
    avg π D (T * π g * T * π k * T) x =
      ∫ y, f y • avg π D (T * π (g * y * k) * T) x ∂μ := by
  let Y (d : D) := π d.val * T * π g
  let u (d : D) := π k (T (π d.val⁻¹ x))
  have hint := isometricActionIntegrand_integrable μ π hn hm f hf
  have hsum : ∀ d ∈ Finset.univ, Integrable (fun y => Y d (f y • π y (u d))) μ :=
    fun d _ => (Y d).integrable_comp (hint _)
  calc
    _ = ∑ d : D, Y d (T (u d)) := by simp only [avg, _root_.sum_apply, Y, u, mul_apply_eq_comp]
    _ = ∑ d : D, ∫ y, Y d (f y • π y (u d)) ∂μ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [ht, (Y d).integral_comp_comm (hint _)]
    _ = _ := by
      rw [← integral_finsetSum _ hsum]
      simp only [avg, _root_.sum_apply, Y, u, map_mul, mul_apply_eq_comp, Finset.smul_sum, map_smul]

include h in
omit [CompleteSpace H] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem avg_insert (ht' : KPTraceFiniteType π T K D A) {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) :
    avg π D (T * π a * T * π b * T) =
      (Fintype.card D : ℂ) • (T * π a * T * π b * T) := by
  apply avg_fixed
  intro d
  have hT : Commute (π d.val) T := ht'.invariant _ (h.le d.property)
  exact (((hT.mul_right ((h.diagonal a ha d).map π)).mul_right hT).mul_right
    ((h.diagonal b hb d).map π)).mul_right hT

variable [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsMulRightInvariant]

include h hf in
/-- An integrable test with the specified finite translate symmetry acts
by trace-class operators on irreducible unitary representations. -/
theorem smoothing : KPTraceSmoothing μ f := by
  intro H _ _ _ π hn hc hi
  have hu (g : G) (x y : H) : ⟪π g x, π g y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hn g) x y
  have hm (x : H) : AEStronglyMeasurable (fun g => π g x) μ := (hc x).aestronglyMeasurable
  let T := integratedIsometricAction μ π hn hm f hf
  have ht (x : H) : T x = ∫ g, f g • π g x ∂μ := rfl
  refine ⟨T, ?_, ht⟩
  obtain ⟨ht', hexp⟩ := h.finite_type π T μ hf hn hm ht
  apply ht'.traceClass hu hi
  intro a ha b hb
  have hp : MeasurePreserving τ μ μ := ⟨τ.continuous.measurable,
    Whittaker.map_eq_self_of_antiInvolution τ h.reverse h.involutive μ⟩
  have hnz : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (smul_right_inj hnz).mp
  rw [← h.avg_insert π T ht' ha hb, ← h.avg_insert π T ht' hb ha]
  ext1 x
  rw [avg_integral π T μ hf hn hm ht, avg_integral π T μ hf hn hm ht,
    ← hp.integral_comp τ.measurableEmbedding (fun y =>
      f y • avg π D (T * π (b * y * a) * T) x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [h.fixed]
  by_cases hy : f y = 0
  · rw [hy, zero_smul, zero_smul]
  · have hmem := P.mul_mem (P.mul_mem (h.pos ha) (h.support y hy)) (h.pos hb)
    rw [h.avg_reverse π T ht' hexp _ hmem, h.reverse, h.reverse, h.symm a ha, h.symm b hb,
      mul_assoc b]

end KPTraceCompactSymmetry
end Langlands.KazhdanPatterson
