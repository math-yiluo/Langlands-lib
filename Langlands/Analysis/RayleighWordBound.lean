import Langlands.Analysis.RayleighWordFilter
import Mathlib.Data.Set.Finite.List

/-! # Bounds on operator words at a sum of squares eigenvector -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

variable {N ι V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : RayleighSystem N ι V H)

/-- A bound for the commutator after any prefix, in a seminorm given by `J`. -/
def BracketBound (n : N) (J : V →ₗ[ℝ] W) (δ : ℝ) : Prop :=
  ∀ (u : V) (w : List ι) (M : ℝ), (∀ k, ‖J (D.word n w (D.op k n u))‖ ≤ M) →
    ∀ i j, ‖J (D.word n w (D.op i n (D.op j n u) - D.op j n (D.op i n u)))‖ ≤ δ * M

variable {D} {n : N} {J : V →ₗ[ℝ] W} {δ : ℝ}

/-- Commuting one operator through a word costs one bracket for each letter. -/
theorem BracketBound.word (h : D.BracketBound n J δ) (i : ι) (u : V) (w t : List ι) (M : ℝ)
    (hb : ∀ l : List ι, l.length ≤ t.length + w.length → ‖J (D.word n l u)‖ ≤ M) :
    ‖J (D.word n t (D.op i n (D.word n w u) - D.word n w (D.op i n u)))‖ ≤
      w.length * (δ * M) := by
  induction w generalizing t with
  | nil => simp
  | cons j w ih =>
    have h₁ := h (D.word n w u) t M (fun k => by
      simpa only [word_append, word_cons] using hb (t ++ k :: w) (by simp)) i j
    have h₂ := ih (t ++ [j]) (fun l hl => hb l (by simp at hl ⊢; omega))
    have he : D.op i n (D.word n (j :: w) u) - D.word n (j :: w) (D.op i n u) =
        (D.op i n (D.op j n (D.word n w u)) - D.op j n (D.op i n (D.word n w u))) +
          D.op j n (D.op i n (D.word n w u) - D.word n w (D.op i n u)) := by
      simp only [word_cons, map_sub]; abel
    rw [he, map_add, map_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ),
      add_mul, one_mul]
    simp only [word_append, word_cons, word_nil] at h₂
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

variable [Fintype ι]

/-- Sum of squares before applying the map to the ambient space. -/
def laplace (D : RayleighSystem N ι V H) (n : N) : Module.End ℝ V :=
  ∑ i, (D.op i n).comp (D.op i n)

theorem BracketBound.laplace (h : D.BracketBound n J δ) (v : V) (w : List ι) (M : ℝ)
    (hb : ∀ l : List ι, l.length ≤ w.length + 1 → ‖J (D.word n l v)‖ ≤ M) :
    ‖J (D.laplace n (D.word n w v) - D.word n w (D.laplace n v))‖ ≤
      Fintype.card ι * (2 * w.length * (δ * M)) := by
  simp only [RayleighSystem.laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := h.word i v w [i] M (fun l hl => hb l (by simp at hl; omega))
  have h₂ := h.word i (D.op i n v) w [] M (fun l hl => by
    simpa only [word_append, word_cons, word_nil] using hb (l ++ [i]) (by simp at hl ⊢; omega))
  simp only [word_cons, word_nil, map_sub] at h₁ h₂
  rw [two_mul, add_mul]
  rw [map_sub, ← sub_add_sub_cancel _ (J (D.op i n (D.word n w (D.op i n v))))]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- An energy inequality allowing an error of order one in the operators. -/
def EnergyBound (D : RayleighSystem N ι V H) (n : N) (J : V →ₗ[ℝ] W) : Prop :=
  ∀ (u : V) (M : ℝ), (∀ j, ‖J (D.op j n u)‖ ≤ M) →
    ∀ i, ‖J (D.op i n u)‖ ^ 2 ≤ ‖J u‖ * (‖J (D.laplace n u)‖ + M)

/-- The ambient pairing satisfies the energy inequality with no error term needed. -/
theorem energyBound_incl (D : RayleighSystem N ι V H) (n : N) : D.EnergyBound n D.incl := by
  intro u M hM i
  have h : ‖D.incl (D.op i n u)‖ ^ 2 ≤ ∑ j, ‖D.incl (D.op j n u)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖D.incl (D.op j n u)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  have he : ∑ j, ‖D.incl (D.op j n u)‖ ^ 2 = inner ℝ (D.incl u) (D.incl (D.laplace n u)) := by
    simp only [laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, inner_sum,
      ← real_inner_self_eq_norm_sq, D.symm]
  rw [he] at h
  exact h.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right ((norm_nonneg _).trans (hM i))) (norm_nonneg _)))

private theorem max_step (h : D.BracketBound n J δ) (hδ : δ ≤ 1) (he : D.EnergyBound n J)
    (v : V) {b : ℝ} (hb : |b| ≤ 2) (hv : D.laplace n v = b • v)
    (m : ℕ) {K : ℝ} (hk : ∀ l : List ι, l.length ≤ m → ‖J (D.word n l v)‖ ≤ K)
    (l : List ι) (hl : l.length ≤ m + 1) :
    ‖J (D.word n l v)‖ ≤ (Fintype.card ι * (2 * (m:ℝ)) + 3) * K := by
  let S := (List.finite_length_le ι (m+1)).toFinset
  have mem (w : List ι) : w ∈ S ↔ w.length ≤ m+1 := Set.Finite.mem_toFinset _
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S (fun w => ‖J (D.word n w v)‖)
    ⟨l, (mem l).mpr hl⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hk [] (Nat.zero_le _))
  have hw' := (mem w).mp hw
  refine (hmax l ((mem l).mpr hl)).trans ?_
  cases w with
  | nil =>
    exact (hk [] (Nat.zero_le _)).trans (le_mul_of_one_le_left hK
      (by linarith [show (0:ℝ) ≤ Fintype.card ι * (2 * (m:ℝ)) by positivity]))
  | cons i w =>
    have hw₀ : w.length ≤ m := Nat.le_of_succ_le_succ hw'
    let M := ‖J (D.op i n (D.word n w v))‖
    have hM : 0 ≤ M := norm_nonneg _
    have hb' (t : List ι) (ht : t.length ≤ m+1) : ‖J (D.word n t v)‖ ≤ M := hmax t ((mem t).mpr ht)
    let B : ℝ := Fintype.card ι * (2 * (m:ℝ))
    have hd : ‖J (D.laplace n (D.word n w v)) - b • J (D.word n w v)‖ ≤ B * M := by
      have hh := h.laplace v w M (fun t ht => hb' t (by omega))
      rw [hv, map_sub, map_smul, map_smul] at hh
      refine hh.trans ?_
      unfold B
      rw [mul_assoc (Fintype.card ι : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM hδ) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) hM)
    have h₁ : ‖J (D.laplace n (D.word n w v))‖ ≤ B * M + 2 * M := by
      refine (norm_le_norm_sub_add _ (b • J (D.word n w v))).trans (add_le_add hd ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hb (hb' w (by omega)) (norm_nonneg _) (by norm_num)
    have h₂ : M ^ 2 ≤ K * (B * M + 2 * M + M) := by
      refine (he (D.word n w v) M (fun j => hb' (j :: w) hw') i).trans ?_
      exact mul_le_mul (hk w hw₀) (add_le_add_left h₁ _) (by positivity) hK
    change M ≤ (B + 3) * K
    rcases hM.eq_or_lt with h0 | hpos
    · rw [← h0]; unfold B; positivity
    apply le_of_mul_le_mul_right _ hpos
    linarith

/-- Uniform factor for words of length at most `m` with `d` operators. -/
def wordFactor (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (d * (2 * (m:ℝ)) + 3) * wordFactor d m

theorem wordFactor_nonneg (d m : ℕ) : 0 ≤ wordFactor d m := by
  induction m with
  | zero => simp [wordFactor]
  | succ m ih => rw [wordFactor]; positivity

/-- On an eigenvector of the sum of squares with eigenvalue of absolute value
at most two, the energy and bracket bounds give uniform control in every order. -/
theorem BracketBound.norm_word_le (h : D.BracketBound n J δ) (hδ : δ ≤ 1) (he : D.EnergyBound n J)
    (v : V) {b : ℝ} (hb : |b| ≤ 2) (hv : D.laplace n v = b • v)
    (m : ℕ) (l : List ι) (hl : l.length ≤ m) :
    ‖J (D.word n l v)‖ ≤ wordFactor (Fintype.card ι) m * ‖J v‖ := by
  induction m generalizing l with
  | zero =>
    have hl' : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [hl', wordFactor]
  | succ m ih =>
    rw [wordFactor, mul_assoc (_ + 3)]
    exact max_step h hδ he v hb hv m ih l hl

end Langlands.Analysis.RayleighSystem
