import Langlands.Algebra.ArtinHasseProjection

/-! # Weighted products in Artin–Hasse coordinates -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  (a : ℤ_[p] →+* R)

/-- Evaluate the monomial indexed by a list of degrees. -/
def term (f : R⟦X⟧) (l : List ℕ) : R := (l.map fun i => coeff i f).prod

@[simp] theorem term_append (f : R⟦X⟧) (l r : List ℕ) :
    term f (l ++ r) = term f l * term f r := by simp [term]

/-- Pairs of values of a common linear combination of monomials of weight `n`
in positive coefficients of index at most `b`. -/
inductive Combination (f g : R⟦X⟧) (b n : ℕ) : R → R → Prop
  | zero : Combination f g b n 0 0
  | monomial (l : List ℕ) (hl : ∀ i ∈ l, 0 < i ∧ i ≤ b) (hs : l.sum = n) :
      Combination f g b n (term f l) (term g l)
  | add {x y u v : R} : Combination f g b n x y → Combination f g b n u v →
      Combination f g b n (x + u) (y + v)
  | scale (r : R) {x y : R} : Combination f g b n x y → Combination f g b n (r * x) (r * y)

namespace Combination

variable {f g : R⟦X⟧} {b c n m : ℕ} {x y u v : R}

theorem mono (h : Combination f g b n x y) (e : b ≤ c) : Combination f g c n x y := by
  induction h with
  | zero => exact .zero
  | monomial l hl hs => exact .monomial l (fun i hi => ⟨(hl i hi).1, (hl i hi).2.trans e⟩) hs
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale r _ h => exact .scale r h

theorem sub (h : Combination f g b n x y) (k : Combination f g b n u v) :
    Combination f g b n (x-u) (y-v) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem mul (h : Combination f g b n x y) (k : Combination f g b m u v) :
    Combination f g b (n+m) (x*u) (y*v) := by
  induction h with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ h₁ h₂ => rw [add_mul, add_mul]; exact .add h₁ h₂
  | scale r _ h => rw [mul_assoc, mul_assoc]; exact .scale r h
  | monomial l hl hs =>
    induction k with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ h₁ h₂ => rw [mul_add, mul_add]; exact .add h₁ h₂
    | scale r _ h => rw [mul_left_comm _ r, mul_left_comm (term g l) r]; exact .scale r h
    | monomial t ht he =>
      rw [← term_append, ← term_append]
      apply monomial (l ++ t) _ (by rw [List.sum_append, hs, he])
      intro i hi
      exact (List.mem_append.mp hi).elim (hl i) (ht i)

theorem one : Combination f g b 0 1 1 := .monomial [] (by simp) rfl

theorem pow (h : Combination f g b n x y) (k : ℕ) :
    Combination f g b (n*k) (x^k) (y^k) := by
  induction k with
  | zero => rw [mul_zero, pow_zero, pow_zero]; exact one
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

theorem single (hn : 0 < n) (hb : n ≤ b) : Combination f g b n (coeff n f) (coeff n g) := by
  simpa [term] using (monomial (f := f) (g := g) (b := b) (n := n) [n]
    (by simpa using And.intro hn hb) (by simp))

theorem piece_coeff (h : Combination f g b n x y) (hn : n ≠ 0) (i : ℕ) :
    Combination f g b i (coeff i (piece a x n)) (coeff i (piece a y n)) := by
  rw [piece, piece, dite_eq_right hn, dite_eq_right hn]
  by_cases e : n ∣ i
  · obtain ⟨j, rfl⟩ := e
    rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale, coeff_rescale,
      mul_comm (x^j), mul_comm (y^j)]
    exact .scale _ (h.pow j)
  rw [coeff_expand_of_not_dvd _ _ _ e, coeff_expand_of_not_dvd _ _ _ e]
  exact .zero

theorem series_mul {F G U V : R⟦X⟧}
    (h : ∀ i, Combination f g b i (coeff i F) (coeff i G))
    (k : ∀ i, Combination f g b i (coeff i U) (coeff i V)) (n : ℕ) :
    Combination f g b n (coeff n (F*U)) (coeff n (G*V)) := by
  rw [coeff_mul, coeff_mul]
  suffices ∀ s : Finset (ℕ × ℕ), (∀ i ∈ s, i.1 + i.2 = n) →
      Combination f g b n (∑ i ∈ s, coeff i.1 F * coeff i.2 U)
        (∑ i ∈ s, coeff i.1 G * coeff i.2 V) from
    this _ fun _ hi => Finset.mem_antidiagonal.mp hi
  intro s
  induction s using Finset.induction_on with
  | empty => intro; rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    intro e
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    apply add _ (ih (fun j hj => e j (Finset.mem_insert_of_mem hj)))
    exact (e i (Finset.mem_insert_self _ _)) ▸ (h i.1).mul (k i.2)

end Combination

theorem approx_combination (f g : R⟦X⟧) (b i : ℕ) : Combination f g b i
    (coeff i (approx a f b)) (coeff i (approx a g b)) := by
  induction b generalizing i with
  | zero =>
    rw [approx, approx, coeff_one]
    split
    · subst i; exact .one
    · exact .zero
  | succ b ih =>
    rw [approx, approx]
    have he := fun i => (ih i).mono (Nat.le_succ b)
    exact Combination.series_mul he (Combination.piece_coeff a
      ((Combination.single (Nat.succ_pos b) le_rfl).sub (he _)) (Nat.succ_ne_zero b)) i

theorem coord_combination (f g : R⟦X⟧) {n : ℕ} (hn : 0 < n) :
    Combination f g n n (coord a f n) (coord a g n) :=
  (Combination.single hn le_rfl).sub ((approx_combination a f g (n-1) n).mono (by omega))

theorem coord_eq_mul {f g : R⟦X⟧} {n : ℕ} (hn : 0 < n) {r : R}
    (h : ∀ l : List ℕ, (∀ i ∈ l, 0 < i ∧ i ≤ n) → l.sum = n → term f l = r * term g l) :
    coord a f n = r * coord a g n := by
  have he := coord_combination a f g hn
  generalize coord a f n = x, coord a g n = y at he ⊢
  induction he with
  | zero => rw [mul_zero]
  | monomial l hl hs => exact h l hl hs
  | add _ _ h₁ h₂ => rw [h₁, h₂, mul_add]
  | scale c _ ih => rw [ih, mul_left_comm]

theorem coord_congr {f g : R⟦X⟧} {n : ℕ} (hn : 0 < n)
    (h : ∀ l : List ℕ, (∀ i ∈ l, 0 < i ∧ i ≤ n) → l.sum = n → term f l = term g l) :
    coord a f n = coord a g n := by
  simpa only [one_mul] using coord_eq_mul a (f := f) (g := g) (r := 1) hn
    (fun l hl hs => by rw [one_mul, h l hl hs])

theorem coord_rescale (f : R⟦X⟧) (r : R) {n : ℕ} (hn : 0 < n) :
    coord a (rescale r f) n = r^n * coord a f n := by
  apply coord_eq_mul a hn
  intro l hl hs
  subst n
  clear hn hl
  induction l with
  | nil => simp [term]
  | cons i l ih =>
    simp only [term, List.map_cons, List.prod_cons, coeff_rescale, List.sum_cons, pow_add] at *
    rw [ih, mul_mul_mul_comm]

theorem Combination.mem {f g : R⟦X⟧} {b n : ℕ} {x y : R} {I : Ideal R}
    (e : Combination f g b n x y)
    (h : ∀ l : List ℕ, (∀ i ∈ l, 0 < i ∧ i ≤ b) → l.sum = n → term f l ∈ I) : x ∈ I := by
  induction e with
  | zero => exact I.zero_mem
  | monomial l hl hs => exact h l hl hs
  | add _ _ h₁ h₂ => exact I.add_mem h₁ h₂
  | scale c _ ih => exact I.mul_mem_left c ih

theorem coord_mem {f : R⟦X⟧} {n : ℕ} (hn : 0 < n) {I : Ideal R}
    (h : ∀ i, 0 < i → i ≤ n → coeff i f ∈ I) : coord a f n ∈ I := by
  apply (coord_combination a f f hn).mem
  rintro (_|⟨i,l⟩) hl hs
  · simp only [List.sum_nil] at hs; omega
  have hi := hl i (List.mem_cons_self ..)
  exact I.mul_mem_right _ (h i hi.1 hi.2)

/-- The nonlinear part only involves products of at least two positive coefficients. -/
theorem coord_sub_mem {f : R⟦X⟧} {n : ℕ} (hn : 0 < n) {I : Ideal R}
    (h : ∀ l : List ℕ, 2 ≤ l.length → (∀ i ∈ l, 0 < i ∧ i < n) → l.sum = n →
      term f l ∈ I) : coeff n f - coord a f n ∈ I := by
  rw [coord, sub_sub_cancel]
  apply (approx_combination a f f (n-1) n).mem
  intro l hl hs
  have he : ∀ i ∈ l, 0 < i ∧ i < n := fun i hi =>
    ⟨(hl i hi).1, by have := (hl i hi).2; omega⟩
  apply h _ _ he hs
  match l with
  | [] => simp at hs; omega
  | [i] => simp at hs; have := (he i (by simp)).2; omega
  | _::_::_ => simp

private theorem approx_expand (f : R⟦X⟧) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    approx a (expand d hd f) n = expand d hd (approx a f (n/d)) := by
  induction n with
  | zero => rw [Nat.zero_div, approx, approx, map_one]
  | succ n ih =>
    rw [approx, ih, Nat.succ_div]
    by_cases h : d ∣ n+1
    · have he : n+1 = d * (n/d + 1) := by
        rw [← show (n+1)/d = n/d + 1 by rw [Nat.succ_div, ite_eq_left h], Nat.mul_div_cancel' h]
      rw [ite_eq_left h, approx, map_mul, he, coeff_expand_mul, coeff_expand_mul,
        piece, piece, dite_eq_right (Nat.mul_ne_zero hd (Nat.succ_ne_zero _)),
        dite_eq_right (Nat.succ_ne_zero _), expand_mul]
    rw [ite_eq_right h, Nat.add_zero, coeff_expand_of_not_dvd _ _ _ h,
      coeff_expand_of_not_dvd _ _ _ h, sub_zero, piece, dite_eq_right (Nat.succ_ne_zero _),
      rescale_zero_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, series_constant, map_one, map_one, map_one, mul_one]
    rfl

theorem coord_expand (f : R⟦X⟧) {d : ℕ} (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) :
    coord a (expand d hd f) (d*n) = coord a f n := by
  have hdiv : (d*n-1)/d = n-1 := by
    have he := Nat.succ_div (a := d*n-1) (b := d)
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hd) hn),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), ite_eq_left (dvd_mul_right _ _)] at he
    omega
  rw [coord, approx_expand _ _ hd, hdiv, coeff_expand_mul, coeff_expand_mul, coord]

end Langlands.ArtinHasse
