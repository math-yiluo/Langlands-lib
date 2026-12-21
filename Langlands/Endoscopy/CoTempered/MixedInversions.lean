import Langlands.Endoscopy.CoTempered.MixedPoles
import Langlands.Endoscopy.CoTempered.BlockOrders

/-! # The six inversion sets on the mixed exponent space -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders RankinSelberg

universe g r
variable {b : ℕ+} {k n : ℕ}

/-- Labels for basis vectors in the decomposition of the isometry space.
The two vectors paired across the outer blocks have opposite weights. -/
inductive Coordinate (b : ℕ+) (k : ℕ)
  | pos (i : Fin b.val)
  | neg (i : Fin b.val)
  | res (j : Fin k)
  | dual (j : Fin k)
  | zero

namespace Coordinate

def weight (p : Parameters b k) : Coordinate b k → ℂ
  | pos i => p (.inl i)
  | neg i => -p (.inl i)
  | res j => p (.inr j)
  | dual j => -p (.inr j)
  | zero => 0

def wing : Coordinate b k → ℤ
  | pos _ => -1
  | neg _ => 1
  | _ => 0

theorem bounds (x : Coordinate b k) : -1 ≤ x.wing ∧ x.wing ≤ 1 := by
  cases x <;> norm_num [wing]

/-- The two orders on the bottom row differ only in the order of the
three wings. Every crossing therefore has a moving root argument. -/
theorem moving (x y : Coordinate b k) (h : x.wing < y.wing) :
    ∃ a : Root b k, ∀ p, weight p x - weight p y = a.value p := by
  cases x <;> cases y <;> norm_num [wing] at h
  · rename_i i j
    exact ⟨.pair i j, fun p => sub_neg_eq_add _ _⟩
  · rename_i i j
    exact ⟨.minus i j, fun _ => rfl⟩
  · rename_i i j
    exact ⟨.plus i j, fun p => sub_neg_eq_add _ _⟩
  · rename_i i
    exact ⟨.single i, fun p => sub_zero _⟩
  · rename_i j i
    exact ⟨.plus i j, fun p => by simp [weight, Root.value, add_comm]⟩
  · rename_i j i
    exact ⟨.minus i j, fun p => by simp [weight, Root.value, sub_eq_add_neg, add_comm]⟩
  · rename_i i
    exact ⟨.single i, fun p => by simp [weight, Root.value]⟩

end Coordinate

/-- Matrix positions transport all six parabolics to the same coordinates. -/
def Crossing (s t : Fin n → ℤ) (i j : Fin n) : Prop := s i < s j ∧ t j < t i

variable (x : Fin n → ℝ) (a : Fin n → ℤ)

/-- At the sorted parabolic the reflection reverses ties and preserves
all strict inequalities of exponents. -/
theorem top_crossing (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (i j : Fin n) :
    Crossing (sorted x a) (sorted x (-a)) i j ↔ x i = x j ∧ a i < a j := by
  have hb : ∀ i, -1 ≤ (-a) i ∧ (-a) i ≤ 1 := by
    intro i
    have := ha i
    simp only [Pi.neg_apply]
    omega
  rw [Crossing, sorted_lt x a ha, sorted_lt x (-a) hb]
  simp only [Pi.neg_apply, neg_lt_neg_iff]
  constructor
  · rintro ⟨h|h,k|k⟩
    · exact (h.not_ge k.le).elim
    · exact (h.ne k.1).elim
    · exact h
    · exact h
  · exact fun h => ⟨Or.inr h, Or.inr ⟨h.1.symm,h.2⟩⟩

theorem bottom_crossing (i j : Fin n) :
    Crossing (bottom x a) (bottom x (-a)) i j ↔ a i < a j := by
  rw [Crossing, bottom_lt, bottom_lt]
  simp only [Pi.neg_apply, neg_lt_neg_iff, neg_inj]
  constructor
  · rintro ⟨h|h,k|k⟩
    · exact h
    · exact h
    · exact k
    · exact (h.2.not_ge k.2.le).elim
  · exact fun h => ⟨Or.inl h, Or.inl h⟩

/-- The four vertical arrows and the sorted reflection, in coordinates
pulled back to the source of the rectangle. -/
inductive RegularStep (x : Fin n → ℝ) (a : Fin n → ℤ) : (Fin n → ℤ) → (Fin n → ℤ) → Prop
  | left : RegularStep x a (sorted x a) (middle x a)
  | long : RegularStep x a (middle x a) (bottom x a)
  | top : RegularStep x a (sorted x a) (sorted x (-a))
  | right : RegularStep x a (sorted x (-a)) (middle x (-a))
  | translated : RegularStep x a (middle x (-a)) (bottom x (-a))

theorem RegularStep.gap {s t : Fin n → ℤ} (h : RegularStep x a s t)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (i j : Fin n) (c : Crossing s t i j) : x j ≤ x i := by
  have hb : ∀ i, -1 ≤ (-a) i ∧ (-a) i ≤ 1 := by
    intro i
    have := ha i
    simp only [Pi.neg_apply]
    omega
  cases h with
  | left => exact ((reorder_inversion x a ha i j).mp c).1.le
  | long => exact ((long_inversion x a i j).mp c).1.le
  | top => exact ((top_crossing x a ha i j).mp c).1.ge
  | right => exact ((reorder_inversion x (-a) hb i j).mp c).1.le
  | translated => exact ((long_inversion x (-a) i j).mp c).1.le

variable {s t : Fin n → ℤ} (labels : Fin n → Coordinate b k)

def exponent (e : Fin k → ℝ) (i : Fin n) : ℝ := ((labels i).weight (exponents b e 0)).re

def wings (i : Fin n) : ℤ := (labels i).wing

/-- A univariate polynomial on the root coordinate of a matrix crossing.
This allows repetitions and nonreduced roots. -/
structure RootPolynomial (s t : Fin n → ℤ) where
  i : Fin n
  j : Fin n
  crosses : Crossing s t i j
  q : ℕ
  hq : 1 < q
  P : Polynomial ℂ
  hP : P ≠ 0
  scale : ℂ
  ne : scale ≠ 0
  shift : ℂ

namespace RootPolynomial

def eval (A : RootPolynomial s t) (z : ℂ) :=
  A.P.eval (spectralPoint A.q (A.scale * z + A.shift))

def value (A : RootPolynomial s t) (p : Parameters b k) :=
  A.eval ((labels A.i).weight p - (labels A.j).weight p)

theorem toEuler (A : RootPolynomial (bottom x (wings labels)) (bottom x (-wings labels))) :
    ∃ E : Euler b k, ∀ p, A.value labels p = E.factor.φ (E.root.value p) := by
  obtain ⟨root, h⟩ := Coordinate.moving (labels A.i) (labels A.j)
    ((bottom_crossing x (wings labels) _ _).mp A.crosses)
  refine ⟨⟨root, A.q, A.hq, A.P, A.hP, A.scale, A.ne, A.shift⟩, fun p => ?_⟩
  rw [value, h]
  rfl

end RootPolynomial

/-- A denominator factored in matrix root coordinates up to a function
regular and nonvanishing at the specialization point. -/
structure RootDenominator (e : Fin k → ℝ) (s t : Fin n → ℤ) (d : Parameters b k → ℂ) where
  unit : Parameters b k → ℂ
  entire : AnalyticOnNhd ℂ unit Set.univ
  nonzero : unit (exponents b e 0) ≠ 0
  factors : List (RootPolynomial s t)
  decomp : ∀ p, d p = unit p * (factors.map fun A => A.value labels p).prod

namespace RootDenominator
variable {labels} {e : Fin k → ℝ} {d : Parameters b k → ℂ}

/-- The one-variable input for the five regular arrows. -/
def Regular (D : RootDenominator labels e s t d) : Prop :=
  ∀ A ∈ D.factors, ∀ z : ℂ, 0 ≤ z.re → A.eval z ≠ 0

theorem atZero (D : RootDenominator labels e s t d)
    (step : RegularStep (exponent labels e) (wings labels) s t) (reg : D.Regular) :
    d (exponents b e 0) ≠ 0 := by
  rw [D.decomp]
  apply mul_ne_zero D.nonzero
  apply List.prod_ne_zero
  intro h
  obtain ⟨A, mem, eq⟩ := List.mem_map.mp h
  apply reg A mem _ _ eq
  rw [Complex.sub_re]
  exact sub_nonneg.mpr (step.gap _ _ (fun i => (labels i).bounds) _ _ A.crosses)

theorem bottomFactors {y : Fin n → ℝ} (D : RootDenominator labels e
    (bottom y (wings labels)) (bottom y (-wings labels)) d) :
    ∃ roots : List (Euler b k), ∀ p,
      d p = D.unit p * poles (roots.map Euler.factor) p := by
  suffices ∀ l : List (RootPolynomial (bottom y (wings labels)) (bottom y (-wings labels))),
      ∃ roots : List (Euler b k), ∀ p,
        (l.map fun A => A.value labels p).prod = poles (roots.map Euler.factor) p by
    obtain ⟨roots, eq⟩ := this D.factors
    exact ⟨roots, fun p => by rw [D.decomp, eq]⟩
  intro l
  induction l with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons A l ih =>
    obtain ⟨E, he⟩ := A.toEuler y labels
    obtain ⟨roots, hl⟩ := ih
    refine ⟨E :: roots, fun p => ?_⟩
    rw [List.map_cons, List.prod_cons, he, hl]
    rfl

end RootDenominator

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {e : Fin k → ℝ} {Y : UpperSeries.{g,r} b k K}

set_option maxHeartbeats 1400000 in
/-- Recover the pole data of the six compact arrows from root polynomial
presentations in the three orders. The bottom needs no regularity test. -/
theorem UpperSeries.presentations_of_roots
    (A : Y.P₂.RationalArrow Y.P₁ Y.reorder) (B : Y.P₁.RationalArrow Y.P₀ Y.long)
    (C : Y.P₂.RationalArrow (Y.P₂.translate Y.w₂) Y.sorted)
    (A' : (Y.P₂.translate Y.w₂).RationalArrow Y.wP₁ Y.reorder')
    (B' : Y.wP₁.RationalArrow Y.wP₀ Y.long') (D : Y.P₀.RationalArrow Y.wP₀ Y.bottom)
    (x : Fin n → ℝ) (hx : x = exponent labels e)
    (a : Fin n → ℤ) (ha : a = wings labels)
    (rA : RootDenominator labels e (BlockOrders.sorted x a) (middle x a) A.den)
    (rB : RootDenominator labels e (middle x a) (BlockOrders.bottom x a) B.den)
    (rC : RootDenominator labels e (BlockOrders.sorted x a) (BlockOrders.sorted x (-a)) C.den)
    (rA' : RootDenominator labels e (BlockOrders.sorted x (-a)) (middle x (-a)) A'.den)
    (rB' : RootDenominator labels e (middle x (-a)) (BlockOrders.bottom x (-a)) B'.den)
    (rD : RootDenominator labels e (BlockOrders.bottom x a) (BlockOrders.bottom x (-a)) D.den)
    (ha₁ : rA.Regular) (hb₁ : rB.Regular) (hc₁ : rC.Regular)
    (ha₂ : rA'.Regular) (hb₂ : rB'.Regular) : Nonempty (Y.Presentations e) := by
  subst x a
  obtain ⟨roots, h⟩ := rD.bottomFactors
  exact ⟨⟨A, B, C, A', B', D, rA.atZero .left ha₁, rB.atZero .long hb₁, rC.atZero .top hc₁,
    rA'.atZero .right ha₂, rB'.atZero .translated hb₂, rD.unit, rD.entire, rD.nonzero, roots, h⟩⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
