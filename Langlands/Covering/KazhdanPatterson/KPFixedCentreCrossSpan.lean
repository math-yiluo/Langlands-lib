import Langlands.Covering.KazhdanPatterson.KPFixedCentreCrossComparison

/-! # Joint trace span from two auxiliary comparisons -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson
open Filter
open scoped Classical _root_.Topology

variable {I V K : Type} [Fintype V] {T : V → Type}
  {u : ∀ v, T v → ℂ} {t : ∀ v, I → T v → ℂ} {R : ∀ v, T v → Prop}
  {A : I → Prop} {d : I → ℂ} {b w : V} {g : K → T b} {f : K → T w}

/-- The target vector is in the span of pairs of traces, using the
same index in both factors. -/
def HasKPCrossSpan (p q : K → ℂ) (x y : I → K → ℂ) (Q : Set I) : Prop :=
  (fun k => p k * q k) ∈ Submodule.span ℂ ((fun i k => x i k * y i k) '' Q)

/-- A summable expansion over the allowed pairs suffices on any finite
sample, with no bound on the number of contributing indices. -/
theorem HasKPCrossSpan.of_sum [Fintype K] {p q : K → ℂ} {x y : I → K → ℂ} {Q : Set I}
    (c : I → ℂ) (h : ∀ k, HasSum (fun i => if i ∈ Q then c i * (x i k * y i k) else 0) (p k * q k)) :
    HasKPCrossSpan p q x y Q := by
  let W := Submodule.span ℂ ((fun i k => x i k * y i k) '' Q)
  let r : I → K → ℂ := fun i => if i ∈ Q then c i • fun k => x i k * y i k else 0
  have hr (i) : r i ∈ W := by
    unfold r
    split_ifs with hi
    · exact W.smul_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    exact W.zero_mem
  have ht : Tendsto (fun s : Finset I => ∑ i ∈ s, r i) atTop (𝓝 (fun k => p k * q k)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    simp only [Finset.sum_apply]
    exact (h k).congr_fun fun i => by by_cases hi : i ∈ Q <;> simp [r,hi]
  exact W.closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun s => W.sum_mem fun i _ => hr i)

private theorem prod_two (hne : b ≠ w) (z x : ∀ v, T v)
    (hx : ∀ v, v ≠ b → v ≠ w → x v = z v) (l : ∀ v, T v → ℂ) :
    (∏ v, l v (x v)) = l b (x b) * l w (x w) *
      ∏ v ∈ (Finset.univ.erase b).erase w, l v (z v) := by
  rw [← Finset.mul_prod_erase _ (fun v => l v (x v)) (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ (fun v => l v (x v)) (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ w⟩),
    mul_assoc]
  apply congrArg (l b (x b) * ·)
  apply congrArg (l w (x w) * ·)
  apply Finset.prod_congr rfl
  intro v hv
  rw [hx v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1]

/-- With selectors at the two places, each of the two mixed terms
removes exactly the matching part of the original sum. If the tests
away from the pair kill simultaneous matches, the remaining negative
sum over simultaneous mismatches recovers the target product. -/
theorem HasKPCrossComparison.span [Fintype K]
    (h : ∀ k, HasKPCrossComparison u t R A d (g k) (f k))
    (hne : b ≠ w) (hg : ∀ k, R b (g k)) (hf : ∀ k, R w (f k))
    (z : ∀ v, T v) (hz : ∀ v, R v (z v) ∧ u v (z v) ≠ 0)
    (M : V → I → Prop) (he : ∀ v i, M v i → ∀ x, t v i x = u v x)
    (hb : ∀ i, A i → ¬ M b i → ∀ k, t w i (f k) ≠ 0 → t b i (z b) = 0)
    (hw : ∀ i, A i → ¬ M w i → ∀ k, t b i (g k) ≠ 0 → t w i (z w) = 0)
    (Q : Set I) (hm : ∀ i, A i → (∀ v, v ≠ b → v ≠ w → t v i (z v) ≠ 0) → M b i → M w i → False)
    (hq : ∀ i, A i → (∀ v, v ≠ b → v ≠ w → t v i (z v) ≠ 0) → ¬ M b i → ¬ M w i →
      (∃ k, t b i (g k) ≠ 0 ∧ t w i (f k) ≠ 0) → i ∈ Q) :
    HasKPCrossSpan (fun k => u b (g k)) (fun k => u w (f k)) (fun i k => t b i (g k))
      (fun i k => t w i (f k)) Q := by
  let S := (Finset.univ.erase b).erase w
  let U := ∏ v ∈ S, u v (z v)
  have hu : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => (hz v).2
  let c (i : I) := if A i then (∏ v ∈ S, t v i (z v)) * d i / U else 0
  have off (i : I) (hc : c i ≠ 0) : A i ∧ ∀ v, v ≠ b → v ≠ w → t v i (z v) ≠ 0 := by
    have hi : A i := by by_contra hn; simp [c,hn] at hc
    refine ⟨hi,?_⟩
    intro v hv hv' hv0
    have hvS : v ∈ S := by simp [S,hv,hv']
    have h0 := Finset.prod_eq_zero (f := fun j => t j i (z j)) hvS hv0
    simp [c,hi,h0] at hc
  have pair (k : K) (x : T b) (y : T w) (hx : R b x) (hy : R w y) (hxy : x = g k ∨ y = f k) :
      HasSum (fun i => c i * (t b i x * t w i y)) (u b x * u w y) := by
    let l := Function.update (Function.update z b x) w y
    have h₁ : l b = x := (Function.update_of_ne hne _ _).trans (Function.update_self _ _ _)
    have h₂ : l w = y := Function.update_self _ _ _
    have h₃ (v : V) (hv : v ≠ b) (hv' : v ≠ w) : l v = z v :=
      (Function.update_of_ne hv' _ _).trans (Function.update_of_ne hv _ _)
    have hl (v) : R v (l v) := by
      by_cases hv : v = b
      · subst v; rw [h₁]; exact hx
      by_cases hv' : v = w
      · subst v; rw [h₂]; exact hy
      rw [h₃ v hv hv']; exact (hz v).1
    have ha := (h k l hl (hxy.imp (h₁.trans ·) (h₂.trans ·))).div_const U
    rw [prod_two hne z l h₃ u,h₁,h₂,mul_div_cancel_right₀ _ hu] at ha
    apply ha.congr_fun
    intro i
    by_cases hi : A i
    · rw [ite_eq_left hi,prod_two hne z l h₃ (fun v => t v i),h₁,h₂]
      simp only [c,ite_eq_left hi,div_eq_mul_inv]
      ring
    simp [c,hi]
  apply HasKPCrossSpan.of_sum (fun i => if ¬ M b i ∧ ¬ M w i then -c i else 0)
  intro k
  have hb' := (pair k (z b) (f k) (hz b).1 (hf k) (.inr rfl)).mul_left (u b (g k) / u b (z b))
  have hw' := (pair k (g k) (z w) (hg k) (hz w).1 (.inl rfl)).mul_left (u w (f k) / u w (z w))
  have h₁ : u b (g k) / u b (z b) * (u b (z b) * u w (f k)) = u b (g k) * u w (f k) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hz b).2]
  have h₂ : u w (f k) / u w (z w) * (u b (g k) * u w (z w)) = u b (g k) * u w (f k) := by
    rw [mul_left_comm,div_mul_cancel₀ _ (hz w).2]
  have hs := (hb'.add hw').sub (pair k (g k) (f k) (hg k) (hf k) (.inl rfl))
  rw [h₁,h₂,add_sub_cancel_right] at hs
  apply hs.congr_fun
  intro i
  by_cases hc : c i = 0
  · simp [hc]
  obtain ⟨hi,ho⟩ := off i hc
  let F := c i * (t b i (g k) * t w i (f k))
  have eb : u b (g k) / u b (z b) * (c i * (t b i (z b) * t w i (f k))) =
      if M b i then F else 0 := by
    split_ifs with hbi
    · unfold F
      rw [he b i hbi,he b i hbi,mul_left_comm,← mul_assoc (u b (g k) / _),div_mul_cancel₀ _ (hz b).2]
    by_cases ht : t w i (f k) = 0
    · simp [ht]
    simp [hb i hi hbi k ht]
  have ew : u w (f k) / u w (z w) * (c i * (t b i (g k) * t w i (z w))) =
      if M w i then F else 0 := by
    split_ifs with hwi
    · unfold F
      rw [he w i hwi,he w i hwi,mul_left_comm,mul_left_comm (u w (f k) / _),div_mul_cancel₀ _ (hz w).2]
    by_cases ht : t b i (g k) = 0
    · simp [ht]
    simp [hw i hi hwi k ht]
  rw [eb,ew]
  by_cases hbi : M b i
  · simp [hbi,(show ¬ M w i from hm i hi ho hbi),F]
  by_cases hwi : M w i
  · simp [hbi,hwi,F]
  by_cases hQ : i ∈ Q
  · simp [hbi,hwi,hQ]
  have h0 : t b i (g k) * t w i (f k) = 0 := by
    by_contra hn
    exact hQ (hq i hi ho hbi hwi ⟨k,(mul_ne_zero_iff.mp hn)⟩)
  simp [hbi,hwi,hQ,h0]

end Langlands.KazhdanPatterson
