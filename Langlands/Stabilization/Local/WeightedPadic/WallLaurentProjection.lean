import Langlands.Stabilization.Local.WeightedPadic.WallFrequencies

/-! # Projection of a Laurent sum onto a wall character -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.WeightedPadic.Wall

section Independence
variable {ι G W : Type*} [AddZeroClass G] [AddCommGroup W] [Module ℂ W]

/-- Separate a single frequency by subtracting translates. -/
private theorem fiber_zero (χ : ι → G → ℂ) (h0 : ∀ i, χ i 0 = 1)
    (ha : ∀ i s t, χ i (s + t) = χ i s * χ i t) (c : G → ℂ)
    (I : Finset ι) (a : ι → W) (h : ∀ t, ∑ i ∈ I, χ i t • a i = 0) :
    ∑ i ∈ I with χ i = c, a i = 0 := by
  induction I using Finset.strongInductionOn generalizing a with
  | _ I ih =>
    by_cases hc : ∀ j ∈ I, χ j = c
    · rw [Finset.filter_true_of_mem hc]
      simpa only [h0, one_smul] using h 0
    push Not at hc
    obtain ⟨j,hj,hjc⟩ := hc
    obtain ⟨t,ht⟩ : ∃ t, c t ≠ χ j t := Function.ne_iff.mp hjc.symm
    let b := fun i => (χ i t - χ j t) • a i
    have hb (s : G) : ∑ i ∈ I.erase j, χ i s • b i = 0 := by
      rw [Finset.sum_erase _ (by simp [b])]
      calc
        _ = (∑ i ∈ I, χ i (s + t) • a i) - χ j t • ∑ i ∈ I, χ i s • a i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [b, ha, smul_smul, smul_sub, mul_comm (χ j t), sub_smul]
        _ = 0 := by rw [h, h, smul_zero, sub_zero]
    have he := ih _ (Finset.erase_ssubset hj) b hb
    have hf : (I.erase j).filter (fun i => χ i = c) = I.filter (fun i => χ i = c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      grind
    rw [hf] at he
    apply (smul_eq_zero.mp (show (c t - χ j t) • (∑ i ∈ I with χ i = c, a i) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ht)
    rw [Finset.smul_sum, ← he]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [b, (Finset.mem_filter.mp hi).2]

theorem fiber_eq (χ : ι → G → ℂ) (h0 : ∀ i, χ i 0 = 1)
    (ha : ∀ i s t, χ i (s + t) = χ i s * χ i t) (c : G → ℂ)
    (I J : Finset ι) (a b : ι → W)
    (h : ∀ t, ∑ i ∈ I, χ i t • a i = ∑ i ∈ J, χ i t • b i) :
    ∑ i ∈ I with χ i = c, a i = ∑ i ∈ J with χ i = c, b i := by
  have he := fiber_zero (Sum.elim χ χ) (fun i => by cases i <;> apply h0)
    (fun i => by cases i <;> apply ha) c (I.disjSum J) (Sum.elim a (-b)) (by
      intro t
      simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, smul_neg,
        Finset.sum_neg_distrib, h t, add_neg_cancel])
  rw [Finset.sum_filter, Finset.sum_disjSum] at he
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  have negIf (p : Prop) [Decidable p] (w : W) : -(if p then w else 0) = if p then -w else 0 := by
    split <;> simp
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, negIf] at he ⊢
  exact he

end Independence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (e : E ≃ₗ[ℝ] V) (v : V)

/-- Retain the terms with the same wall character as `x` and remove their common monomial. -/
def project (x : Λ) (p : Λ →₀ W) : Λ →₀ W :=
  ∑ y ∈ p.support with frequency e v y = frequency e v x, Finsupp.single (y - x) (p y)

omit [Module ℂ W] in
theorem project_line [FiniteDimensional ℝ V] (x : Λ) (p : Λ →₀ W) {y : Λ}
    (hy : y ∈ (project e v x p).support) : ∃ c : ℝ, e y.val = c • v := by
  apply Finsupp.mem_support_iff.mp at hy
  rw [project, Finsupp.finsetSum_apply] at hy
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have he : i - x = y := by
    by_contra h
    exact hn (Finsupp.single_eq_of_ne (Ne.symm h))
  rw [← he]
  exact same_line e v (Finset.mem_filter.mp hi).2

theorem project_eval (x : Λ) (p : Λ →₀ W) (z : ComplexTwist Λ) :
    twistValues z x • laurent (project e v x p) (twistValues z) =
      ∑ y ∈ p.support with frequency e v y = frequency e v x, twistValues z y • p y := by
  unfold project laurent
  rw [Finsupp.sum_finsetSum _ _ _ (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum_single_index (h := fun x (w : W) => twistValues z x • w) (smul_zero _), smul_smul]
  have ht : twistValues z x * twistValues z (y - x) = twistValues z y := by
    change ↑(z (Multiplicative.ofAdd x) * z (Multiplicative.ofAdd (y - x))) = (_ : ℂ)
    rw [← map_mul, ← ofAdd_add, add_sub_cancel]
    rfl
  rw [ht]

theorem exists_project (p : Λ →₀ ℂ) (z : ComplexTwist Λ) (h : laurent p (twistValues z) ≠ 0) :
    ∃ x, laurent (project e v x p) (twistValues z) ≠ 0 := by
  by_contra! hn
  apply h
  unfold laurent Finsupp.sum
  rw [← Finset.sum_fiberwise_of_maps_to (g := frequency e v)
    (t := p.support.image (frequency e v)) (fun _ => Finset.mem_image_of_mem _)]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
  rw [← project_eval, hn, smul_zero]

/-- Laurent evaluation along unitary translates parallel to the wall. -/
def orbit (p : Λ →₀ W) (z : ComplexTwist Λ) (l : Tangent v) : W :=
  ∑ y ∈ p.support, frequency e v y l • (twistValues z y • p y)

private theorem frequency_zero (x : Λ) : frequency e v x 0 = 1 := by
  simp [frequency]

private theorem orbit_ne (x : Λ) (p : Λ →₀ ℂ) (z : ComplexTwist Λ)
    (hp : laurent (project e v x p) (twistValues z) ≠ 0) : ∃ l, orbit e v p z l ≠ 0 := by
  by_contra! hn
  have he := fiber_zero (frequency e v) (frequency_zero e v) (frequency_add e v)
    (frequency e v x) p.support (fun i => twistValues z i • p i) hn
  rw [← project_eval] at he
  exact smul_ne_zero (Units.ne_zero _) hp he

section Analytic
open Filter
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem orbit_analytic (p : Λ →₀ Y) (z : ComplexTwist Λ) :
    AnalyticOnNhd ℝ (orbit e v p z) Set.univ := by
  have he : orbit e v p z =
      ∑ y ∈ p.support, (fun l => frequency e v y l • (twistValues z y • p y)) := by
    ext l
    simp only [orbit, Finset.sum_apply]
  rw [he]
  refine Finset.analyticOnNhd_sum _ fun y _ l _ => ?_
  exact (frequency_analytic e v y l).smul analyticAt_const

/-- An identity on all translates off the original denominator holds after projection,
including at points where only the projected denominator is known to be nonzero. -/
theorem project_identity (x : Λ) (p : Λ →₀ Y) (q : Λ →₀ ℂ) (z : ComplexTwist Λ) (T : Y)
    (hq : laurent (project e v x q) (twistValues z) ≠ 0)
    (h : ∀ l, orbit e v q z l ≠ 0 → orbit e v p z l = orbit e v q z l • T) :
    laurent (project e v x p) (twistValues z) = laurent (project e v x q) (twistValues z) • T := by
  obtain ⟨l,hl⟩ := orbit_ne e v x q z hq
  have ha := orbit_analytic e v q z
  have hb : AnalyticOnNhd ℝ (fun t => orbit e v q z t • T) Set.univ :=
    fun t ht => (ha t ht).smul analyticAt_const
  have he : orbit e v p z = fun t => orbit e v q z t • T := by
    apply (orbit_analytic e v p z).eq_of_eventuallyEq hb (z₀ := l)
    filter_upwards [(ha l trivial).continuousAt.eventually_ne hl] with t ht using h t ht
  have hf := fiber_eq (frequency e v) (frequency_zero e v) (frequency_add e v)
    (frequency e v x) p.support q.support (fun i => twistValues z i • p i)
    (fun i => (twistValues z i • q i) • T) (by
      intro t
      simpa only [orbit, Finset.sum_smul, smul_smul, smul_eq_mul, mul_assoc] using congrFun he t)
  apply smul_right_injective Y (show twistValues z x ≠ 0 from Units.ne_zero _)
  dsimp only
  rw [project_eval, hf, ← Finset.sum_smul, ← project_eval, smul_smul, smul_eq_mul]

end Analytic
end Langlands.Stabilization.Local.WeightedPadic.Wall
