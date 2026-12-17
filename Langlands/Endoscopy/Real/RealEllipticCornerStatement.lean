import Langlands.Endoscopy.Real.RealEllipticExponentialStatement
import Langlands.Endoscopy.Real.RealTorusCentralizerStatement

/-! # The signs of a real toral representative meeting the principal section -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal hiding matrix
open EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticSplitting EllipticToral EllipticCone
  EllipticDescent EllipticSingular EllipticExponential EllipticAxes

namespace EllipticCorner

/-- The unique axis of grade `m` for `m > 0`. -/
def highest (m : ℕ) [NeZero m] : Index m := .inl (some 0)

end EllipticCorner

open EllipticCorner

/-- The entry from highest to lowest grade in the first power in which it can be nonzero. -/
def RealEllipticCornerStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (Z : algebra m), AtLeast grade (-1) (matrix Z) →
    (∀ a : Upper m, EllipticWord.height m (coroot a) = 1 →
      matrix Z (row a) (col a) = (4 * (m : ℂ))⁻¹) →
    (matrix Z ^ (2*m)) (highest m).swap (highest m) =
      2 * (-1 : ℂ)^m * ((4 * (m : ℂ))⁻¹)^(2*m)

namespace EllipticCorner

variable {m : ℕ} {Q T R : Mat m} {k : Fin m → ℝ}

theorem inverse_entry (ho : EllipticFiltration.Isometry Q) (hi : Q * R = 1) (i j : Index m) :
    R i j = Q j.swap i.swap := by
  let B : Mat m := Matrix.of fun i j => Q j.swap i.swap
  have hB : B * Q = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := ho v u.swap
    simp only [B, Matrix.of_apply]
    have hv : v.swap = u.swap ↔ u = v := by
      constructor
      · intro e; simpa using congrArg Sum.swap e.symm
      · rintro rfl; rfl
    simp only [hv] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have e : R = B := by rw [← one_mul R, ← hB, mul_assoc, hi, mul_one]
  rw [e]; rfl

theorem power (ht : T * Q = Q * Matrix.diagonal (frequency k)) (hi : Q * R = 1) (n : ℕ) :
    T ^ n = Q * Matrix.diagonal (fun j => frequency k j ^ n) * R := by
  have h : T ^ n * Q = Q * Matrix.diagonal (fun j => frequency k j ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, ht, mul_assoc, Matrix.diagonal_mul_diagonal]
      simp_rw [pow_succ']
  rw [← h, mul_assoc, hi, mul_one]

def node (k : Fin m → ℝ) (i : Half m) : ℝ := extend k i ^ 2

theorem frequency_pow (k : Fin m → ℝ) (i : Half m) (n : ℕ) :
    frequency k (.inl i) ^ (2*n) = (-1 : ℂ)^n * (node k i : ℂ)^n ∧
    frequency k (.inr i) ^ (2*n) = (-1 : ℂ)^n * (node k i : ℂ)^n := by
  simp only [frequency, pow_mul, neg_sq, mul_pow, Complex.I_sq, node, Complex.ofReal_pow]
  constructor <;> ring

theorem even_entry (ht : T * Q = Q * Matrix.diagonal (frequency k))
    (ho : EllipticFiltration.Isometry Q) (hi : Q * R = 1) (a : Index m) (n : ℕ) :
    (T ^ (2*n)) a.swap a = 2 * (-1 : ℂ)^n * ∑ i : Half m,
      (node k i : ℂ)^n * (Q a.swap (.inl i) * Q a.swap (.inr i)) := by
  rw [power ht hi, Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, inverse_entry ho hi, inverse_entry ho hi,
    (frequency_pow k i n).1, (frequency_pow k i n).2]
  simp only [Sum.swap_inl, Sum.swap_inr]
  ring

theorem bounded_pow (h : AtLeast grade (-1) T) (n : ℕ) : AtLeast grade (-(n : ℤ)) (T ^ n) := by
  induction n with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by rintro rfl; omega
    simp [hne]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, neg_add]
    exact ih.mul h

variable [NeZero m]

def mass (Q : Mat m) (i : Half m) : ℝ :=
  (Q (highest m).swap (.inl i) * Q (highest m).swap (.inr i)).re

theorem moments (ht : T * Q = Q * Matrix.diagonal (frequency k))
    (ho : EllipticFiltration.Isometry Q) (hi : Q * R = 1) (hb : AtLeast grade (-1) T)
    (he : (T ^ (2*m)) (highest m).swap (highest m) = 2 * (-1 : ℂ)^m * ((4 * (m : ℂ))⁻¹)^(2*m))
    (n : ℕ) (hn : n ≤ m) :
    ∑ i : Half m, node k i ^ n * mass Q i = if n = m then ((4 * (m : ℝ))⁻¹)^(2*m) else 0 := by
  have h : ∑ i : Half m, (node k i : ℂ)^n *
      (Q (highest m).swap (.inl i) * Q (highest m).swap (.inr i)) =
      if n = m then ((4 * (m : ℂ))⁻¹)^(2*m) else 0 := by
    apply mul_left_cancel₀ (show 2 * (-1 : ℂ)^n ≠ 0 by simp)
    rw [← even_entry ht ho hi]
    split
    · subst n; exact he
    rw [mul_zero]
    apply bounded_pow hb
    rw [grade_swap, show grade (highest m) = m by simp [EllipticFiltration.grade, highest, level]]
    omega
  rw [show ((4 * (m : ℂ))⁻¹)^(2*m) = ((((4 * (m : ℝ))⁻¹)^(2*m) : ℝ) : ℂ) by push_cast; rfl] at h
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mass, apply_ite,
    Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h

section Interpolation

variable {I : Type*} [Fintype I] {x v : I → ℝ} {d : ℕ} {c : ℝ}

/-- Evaluate a monic product against weights which kill all moments below degree `d`. -/
theorem monic (hm : ∀ n ≤ d, ∑ i, x i ^ n * v i = if n = d then c else 0)
    (s : Finset I) (n : ℕ) (hn : n + s.card ≤ d) :
    ∑ i, x i ^ n * (∏ j ∈ s, (x i - x j)) * v i = if n + s.card = d then c else 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using hm n (by simpa using hn)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hn ⊢
    have eq (i : I) : x i ^ n * (∏ j ∈ insert a s, (x i - x j)) * v i =
        x i ^ (n+1) * (∏ j ∈ s, (x i - x j)) * v i -
        x a * (x i ^ n * (∏ j ∈ s, (x i - x j)) * v i) := by
      rw [Finset.prod_insert ha, pow_succ]; ring
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ih (n+1) (by omega), ih n (by omega),
      ite_eq_right (show n + s.card ≠ d by omega), mul_zero, sub_zero,
      show n+1+s.card = n+(s.card+1) by omega]

theorem isolate [DecidableEq I] (hm : ∀ n ≤ d, ∑ i, x i ^ n * v i = if n = d then c else 0)
    (hd : Fintype.card I = d+1) (i : I) :
    (∏ j ∈ Finset.univ.erase i, (x i - x j)) * v i = c := by
  have hs : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd, Nat.add_sub_cancel]
  have h := monic hm (Finset.univ.erase i) 0 (by omega)
  simp only [pow_zero, one_mul, hs, zero_add, ite_true] at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · exact h
  intro j _ hj
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by simp), zero_mul]

end Interpolation

/-- Position in descending order, with the zero frequency last. -/
def position (i : Half m) : ℕ := i.elim m Fin.val

omit [NeZero m] in
theorem position_injective : Function.Injective (position (m := m)) := by
  rintro (_ | i) (_ | j) h <;> simp [position] at * <;> omega

omit [NeZero m] in
theorem earlier (i : Half m) :
    ((Finset.univ.erase i).filter fun j => position j < position i).card = position i := by
  let e : Fin m ↪ Half m := ⟨some,fun _ _ h => Option.some.inj h⟩
  have he (j : Fin m) : e j = some j := rfl
  cases i with
  | none =>
    have h : ((Finset.univ.erase (none : Half m)).filter fun j => position j < position (none : Half m)) =
        Finset.univ.map e := by
      ext j
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_map]
      cases j <;> simp [position, he]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]; rfl
  | some i =>
    have h : ((Finset.univ.erase (some i)).filter fun j => position j < position (some i)) =
        (Finset.Iio i).map e := by
      ext j
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_map]
      cases j with
      | none => simp [position, he]
      | some j =>
        simp [position, he]
        exact fun hij => ne_of_lt hij
    rw [h, Finset.card_map, Fin.card_Iio]; rfl

omit [NeZero m] in
theorem order (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {i j : Half m}
    (h : position i < position j) : node k j < node k i := by
  cases i <;> cases j <;> simp [position, node, extend] at h ⊢
  · omega
  · exact sq_pos_of_pos (hp _)
  · exact pow_lt_pow_left₀ (ha h) (hp _).le (by decide)

omit [NeZero m] in
theorem product_sign (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (i : Half m) :
    0 < (-1 : ℝ) ^ position i * ∏ j ∈ Finset.univ.erase i, (node k i - node k j) := by
  have h : (-1 : ℝ) ^ position i =
      ∏ j ∈ Finset.univ.erase i, if position j < position i then (-1 : ℝ) else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const, earlier]
  rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  split
  · rw [neg_one_mul, neg_sub]
    exact sub_pos.mpr (order ha hp ‹_›)
  · rw [one_mul]
    apply sub_pos.mpr
    apply order ha hp
    have hne := (Finset.mem_erase.mp hj).1
    exact lt_of_le_of_ne (le_of_not_gt ‹_›) (fun h => hne (position_injective h.symm))

theorem mass_sign (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (ht : T * Q = Q * Matrix.diagonal (frequency k))
    (ho : EllipticFiltration.Isometry Q) (hi : Q * R = 1) (hb : AtLeast grade (-1) T)
    (he : (T ^ (2*m)) (highest m).swap (highest m) = 2 * (-1 : ℂ)^m * ((4 * (m : ℂ))⁻¹)^(2*m))
    (i : Half m) : 0 < (-1 : ℝ)^position i * mass Q i := by
  have h := isolate (moments ht ho hi hb he) (by simp [Half]) i
  have hpos := product_sign ha hp i
  have hmul := mul_pos hpos (show 0 < (∏ j ∈ Finset.univ.erase i, (node k i - node k j)) *
      mass Q i from h.symm ▸ pow_pos (inv_pos.mpr four_pos) _)
  rw [mul_comm _ (mass Q i), mul_mul_mul_comm] at hmul
  exact pos_of_mul_pos_left hmul (mul_self_nonneg _)

/-- Normalized columns for a signed real plane decomposition, in the split basis. -/
def Columns (s : PairSigns m) (Q : Mat m) : Prop :=
  ∀ (j : Index m) (i : Half m), Q j (.inr i) = (s i : ℤ) * star (Q (realIndex m j) (.inl i))

/-- The signs in descending order of the ordinary frequencies followed by zero. -/
def alternating (m : ℕ) : PairSigns m := fun i => (-1 : ℤˣ) ^ position i

variable {s : PairSigns m}

omit [NeZero m] in
theorem Columns.mul {B : Mat m} (h : Columns s Q)
    (hb : ∀ i j, star (B (realIndex m i) (realIndex m j)) = B i j) : Columns s (B * Q) := by
  intro j i
  rw [Matrix.mul_apply]
  have hz : star ((B * Q) (realIndex m j) (.inl i)) =
      ∑ l, B j l * star (Q (realIndex m l) (.inl i)) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (realIndex m)
      (fun l => B (realIndex m j) l * Q l (.inl i)), star_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [star_mul,hb,mul_comm]
  rw [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h]; ring

theorem Columns.mass_eq (h : Columns s Q) (i : Half m) :
    mass Q i = (s i : ℤ) * Complex.normSq (Q (highest m).swap (.inl i)) := by
  have hfix : realIndex m (highest m).swap = (highest m).swap := by
    unfold realIndex
    split
    · simp [highest, Equiv.swap_apply_def]
    · rfl
  rw [mass,h,hfix,mul_left_comm,Complex.star_def,Complex.mul_conj,Complex.mul_re]
  simp

theorem Columns.eq (h : Columns s Q)
    (hp : ∀ i : Half m, 0 < (-1 : ℝ)^position i * mass Q i) : s = alternating m := by
  funext i
  have he : (-1 : ℝ)^position i = ((alternating m i : ℤ) : ℝ) := by
    simp [alternating, Units.val_pow_eq_pow_val]
  have hx := hp i
  rw [he, h.mass_eq] at hx
  have hn := Complex.normSq_nonneg (Q (highest m).swap (.inl i))
  rcases Int.units_eq_one_or (s i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (alternating m i) with h2 | h2 <;>
    simp [h1,h2] at hx ⊢ <;> linarith

variable {G : Type*} [Group G] [MulAction G (algebra m)] {ρ : G →* Mat m}
  {ι : Point (X m) →* G} {U V : Subgroup G} {S A : MulAut G} {τ F : algebra m → algebra m}
  {E H : algebra m} {w : Fin m → ℝ} {D : Module.Dual ℂ (algebra m)}

theorem of_meets (corner : RealEllipticCornerStatement)
    (k : RealEllipticKillingStatement)
    (r : Realization ρ U V matrix) (t : VectorTorus ρ ι) (a : Actions ρ matrix U V S A τ F)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hc : CartanDual w H)
    {h : G} (hd : Represents D h H)
    (p : Principal E) (ho : Meets S D E) (hc' : Columns s (ρ h)) : s = alternating m := by
  obtain ⟨q,Z,hq,hz,hd'⟩ := ho
  have he := hd.translate k r hd'
  have sc := p.sectionData hz k ha hp hc id id rfl rfl
  have hq' (i j) : star (ρ q⁻¹ (realIndex m i) (realIndex m j)) = ρ q⁻¹ i j := by
    rw [← a.real, map_inv, hq]
  have hg : Columns s (ρ (q⁻¹ * h)) := by rw [map_mul]; exact hc'.mul hq'
  apply hg.eq
  have ht := r.mul (q⁻¹ * h) (-Complex.I • H)
  rw [sc.initial, mul_smul, he, inv_smul_smul] at ht
  exact mass_sign sc.decreasing sc.positive ht.symm (t.isometry _)
    (R := ρ (q⁻¹ * h)⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) sc.bounded
    (corner m Z sc.bounded fun i hi => sc.simple i hi)

omit [NeZero m] in
theorem Columns.rational {T' : Mat m} (h : Columns s Q) (hi : Q * R = 1)
    (ht : T * Q = Q * Matrix.diagonal (frequency k))
    (hr : ∀ i j, T' i j = star (T (realIndex m i) (realIndex m j))) : T' = T := by
  have hv (i : Index m) : realIndex m (realIndex m i) = i := by
    unfold realIndex
    split <;> simp
  have hz (j : Index m) : ∃ c : ℂ, ∀ l, Q l j = c * star (Q (realIndex m l) j.swap) := by
    cases j with
    | inr i => exact ⟨_,fun l => h l i⟩
    | inl i =>
      refine ⟨(s i : ℤ),fun l => ?_⟩
      rw [Sum.swap_inl, h, hv, star_mul, star_star]
      rcases Int.units_eq_one_or (s i) with hs|hs <;> simp [hs]
  have hf (j : Index m) : star (frequency k j.swap) = frequency k j := by
    cases j <;> simp [frequency]
  suffices T' * Q = T * Q by rw [← mul_one T', ← hi, ← mul_assoc, this, mul_assoc, hi, mul_one]
  ext i j
  obtain ⟨c,hc⟩ := hz j
  have e : (T' * Q) i j = c * star ((T * Q) (realIndex m i) j.swap) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (realIndex m)
      (fun l => T (realIndex m i) l * Q l j.swap), star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hr, hc l, star_mul]; ring
  rw [e, ht, Matrix.mul_diagonal, Matrix.mul_diagonal, star_mul, hf, hc i]
  ring

theorem of_cone (corner : RealEllipticCornerStatement) (k : RealEllipticKillingStatement)
    (tr : RealEllipticTripleStatement) (c : RealEllipticConeStatement)
    (ex : RealEllipticExponentialStatement) (r : Realization ρ U V matrix)
    (t : VectorTorus ρ ι) (a : Actions ρ matrix U V S A τ F) (hs : Covers ρ)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hc : CartanDual w H)
    {h : G} (hd : Represents D h H) (hl : InCone S D) (hc' : Columns s (ρ h)) : s = alternating m := by
  obtain ⟨E,p⟩ := tr m
  have he : D = killingForm ℂ (algebra m) (Complex.I • (h • (-Complex.I • H))) := by
    rw [← scalar r, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearMap.ext (hd.eq k r)
  have hr : τ (h • (-Complex.I • H)) = h • (-Complex.I • H) := by
    have ht := r.mul h (-Complex.I • H)
    rw [hc.initial k] at ht
    exact r.faithful (hc'.rational (R := ρ h⁻¹) (by rw [← map_mul,mul_inv_cancel,map_one])
      ht.symm (a.realLie _))
  have ho := localCover c ex r t a hs p
  exact of_meets corner k r t a ha hp hc hd p (InCone.meets k r t a p ho hr he hl) hc'

end EllipticCorner

end Langlands.Endoscopy.Real
