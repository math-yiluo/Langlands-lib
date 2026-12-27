import Langlands.Endoscopy.TransferFactor.ArchCentralInterpolation

/-! # Recovering simultaneous interpolation from asymptotic expansions -/

noncomputable section
open Filter Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

/-- A finite asymptotic scale, indexed from dominant to smallest term. -/
structure Scale {B : Type*} (l : Filter B) (J : Type*) [LinearOrder J] where
  term : J → B → ℂ
  nonzero : ∀ i, ∀ᶠ t in l, term i t ≠ 0
  smaller : ∀ i j, i < j → Tendsto (fun t => term j t / term i t) l (𝓝 0)

namespace Scale
variable {B J : Type*} {l : Filter B} [LinearOrder J] [Fintype J] [OrderTop J]
  (s : Scale l J) {f g : B → ℂ} {a b : J → ℂ}

/-- Only the remainder divided by the smallest term is required to tend to zero. -/
def Expands (f : B → ℂ) (a : J → ℂ) : Prop :=
  Tendsto (fun t => (f t - ∑ j, s.term j t * a j) / s.term ⊤ t) l (𝓝 0)

variable {s}

theorem Expands.const_mul (h : s.Expands f a) (c : ℂ) :
    s.Expands (fun t => c * f t) (fun j => c * a j) := by
  unfold Expands at *
  simpa only [mul_zero, mul_div_assoc', mul_sub, Finset.mul_sum, mul_left_comm c]
    using h.const_mul c

theorem Expands.sum {I : Type*} [Fintype I] {F : I → B → ℂ} {A : I → J → ℂ}
    (h : ∀ i, s.Expands (F i) (A i)) :
    s.Expands (fun t => ∑ i, F i t) (fun j => ∑ i, A i j) := by
  unfold Expands at *
  have ht := tendsto_finsetSum Finset.univ fun i _ => h i
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]

theorem Expands.sub (h : s.Expands f a) (k : s.Expands g b) :
    s.Expands (fun t => f t - g t) (fun j => a j - b j) := by
  unfold Expands at *
  have ht := h.sub k
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [← sub_div, mul_sub, Finset.sum_sub_distrib]
  ring

theorem Expands.zero (h : s.Expands (fun _ => 0) a) (i : J) :
    Tendsto (fun t => (∑ j, s.term j t * a j) / s.term i t) l (𝓝 0) := by
  unfold Expands at h
  simp only [zero_sub, neg_div] at h
  have ht := h.neg
  simp only [neg_neg, neg_zero] at ht
  rcases eq_or_lt_of_le (le_top : i ≤ ⊤) with rfl | hi
  · exact ht
  have hv := ht.mul (s.smaller i ⊤ hi)
  rw [zero_mul] at hv
  apply hv.congr'
  filter_upwards [s.nonzero ⊤] with t hne
  exact div_mul_div_cancel₀ hne

variable [NeBot l]

theorem Expands.eq_zero (h : s.Expands (fun _ => 0) a) (i : J) : a i = 0 := by
  classical
  by_contra hi
  let U := Finset.univ.filter fun j => a j ≠ 0
  have hu : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := U.min' hu
  have hk := (Finset.mem_filter.mp (U.min'_mem hu)).2
  have ht (j : J) : Tendsto (fun t => s.term j t * a j / s.term k t)
      l (𝓝 (if j = k then a k else 0)) := by
    rcases lt_trichotomy j k with hj | rfl | hj
    · have hz : a j = 0 := by
        by_contra hn
        exact hj.not_ge (U.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      simp only [hz, mul_zero, zero_div, ite_eq_right hj.ne]
      exact tendsto_const_nhds
    · rw [ite_eq_left rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [s.nonzero k] with t ht
      rw [mul_comm, mul_div_cancel_right₀ _ ht]
    · rw [ite_eq_right hj.ne']
      have hv := (s.smaller k j hj).mul_const (a j)
      simpa only [zero_mul, div_mul_eq_mul_div] using hv
  have he := tendsto_finsetSum Finset.univ fun j _ => ht j
  simp only [← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact hk (tendsto_nhds_unique he (h.zero k))

theorem Expands.unique (h : s.Expands f a) (k : s.Expands f b) : a = b := by
  have hz := h.sub k
  simp only [sub_self] at hz
  exact funext fun i => sub_eq_zero.mp (hz.eq_zero i)

/-- Every coefficient of a common expansion preserves all finite relations
between the original regular evaluations. -/
theorem interpolates {X R : Type*} {E : X → R → ℂ}
    (F : X → B → ℂ) (A : X → J → ℂ)
    (h : ∀ x, s.Expands (F x) (A x))
    (hr : ∀ t, Interpolates E (fun x => F x t)) (i : J) :
    Interpolates E (fun x => A x i) := by
  apply Interpolates.iff_relations.mpr
  intro U c hc
  have he := Expands.sum fun x : U => (h x.val).const_mul (c x)
  have hz : (fun t => ∑ x : U, c x * F x.val t) = fun _ => 0 := by
    funext t
    exact Interpolates.iff_relations.mp (hr t) U c hc
  rw [hz] at he
  exact he.eq_zero i

theorem interpolates_rows {X R : Type*} {E : X → R → ℂ}
    (r : B → R) (A : X → J → ℂ)
    (h : ∀ x, s.Expands (fun t => E x (r t)) (A x)) (i : J) :
    Interpolates E (fun x => A x i) := by
  apply interpolates _ _ h _ i
  intro t U
  exact ⟨Finsupp.single (r t) 1, fun x _ => by rw [Finsupp.linearCombination_single, one_smul]⟩

end Scale
end Langlands.Endoscopy.TransferFactor.ArchCentral
