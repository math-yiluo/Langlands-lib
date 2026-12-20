import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! # Classical reduced roots and their rank-one based diagrams -/
namespace Langlands.Endoscopy.ClassicalReflection

/-- `outerD` denotes the non-split even orthogonal group. -/
inductive Family
  | sp | oddSO | evenSO | outerD | evenU | oddU
  deriving DecidableEq

namespace Family

/-- Residual standard dimension for `r` remaining split hyperbolic pairs. -/
def residual (f : Family) (r : ℕ) : ℕ :=
  match f with
  | sp | oddU => 2*r + 1
  | outerD => 2*r + 2
  | _ => 2*r

def axes : Family → ℕ
  | evenSO => 0
  | _ => 1

def axisWeight : Family → ℤ
  | sp | evenU => 2
  | _ => 1

theorem axisWeight_pos (f : Family) : 0 < f.axisWeight := by
  cases f <;> decide

def unitary : Family → Bool
  | evenU | oddU => true
  | _ => false

end Family

abbrev Strict (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem card_strict (n : ℕ) : Fintype.card (Strict n) = n * (n-1) / 2 := by
  simpa [Strict, Fintype.card_subtype, Finset.univ_product_univ, Nat.choose_two_right] using
    (Finset.univ : Finset (Fin n)).card_product_filter_lt

abbrev Index (k r : ℕ) := Fin k ⊕ Fin r

/-- Sums in GL positions, mixed roots of either sign and single-axis roots. -/
abbrev Transverse (f : Family) (k r : ℕ) :=
  Strict k ⊕ (Fin k × Fin r × Bool) ⊕ (Fin k × Fin f.axes)

/-- Differences in GL positions and all positive indivisible residual roots. -/
abbrev Internal (f : Family) (k r : ℕ) :=
  Strict k ⊕ (Strict r × Bool) ⊕ (Fin r × Fin f.axes)

abbrev Positive (f : Family) (k r : ℕ) := Internal f k r ⊕ Transverse f k r

variable {f : Family} {k r : ℕ}
open Sum

def signed (b : Bool) (z : ℤ) : ℤ := if b then z else -z

def evaluate (x : Index k r → ℤ) : Positive f k r → ℤ
  | inl (inl p) => x (inl p.val.1) - x (inl p.val.2)
  | inl (inr (inl (p,b))) => x (inr p.val.1) + signed b (x (inr p.val.2))
  | inl (inr (inr (i,_))) => f.axisWeight * x (inr i)
  | inr (inl p) => x (inl p.val.1) + x (inl p.val.2)
  | inr (inr (inl (i,j,b))) => x (inl i) + signed b (x (inr j))
  | inr (inr (inr (i,_))) => f.axisWeight * x (inl i)

/-- A strictly dominant integral cocharacter. -/
def regular : Index k r → ℤ
  | inl i => (k : ℤ) + r - i.val
  | inr i => (r : ℤ) - i.val

def reflect (x : Index k r → ℤ) : Index k r → ℤ
  | inl i => -x (inl i.rev)
  | inr j => x (inr j)

theorem reflect_involutive : Function.Involutive (reflect (k := k) (r := r)) := by
  intro x
  funext i
  cases i <;> simp [reflect]

theorem positive (a : Positive f k r) : 0 < evaluate regular a := by
  rcases a with ((⟨⟨i,j⟩,h⟩ | ⟨⟨⟨i,j⟩,h⟩,b⟩ | ⟨i,t⟩) | (⟨⟨i,j⟩,h⟩ | ⟨i,j,b⟩ | ⟨i,t⟩))
  all_goals simp only [evaluate, regular, signed]
  all_goals try change i.val < j.val at h
  all_goals first | (apply mul_pos f.axisWeight_pos; omega) | split <;> omega | omega

theorem internal_positive (a : Internal f k r) :
    0 < evaluate (reflect regular) (f := f) (inl a) := by
  rcases a with (⟨⟨i,j⟩,h⟩ | ⟨p,b⟩ | ⟨i,t⟩)
  · simp only [evaluate, reflect, regular, Fin.val_rev]
    change i.val < j.val at h
    omega
  · exact positive (f := f) (k := k) (r := r) (inl (inr (inl (p,b))))
  · exact positive (f := f) (k := k) (r := r) (inl (inr (inr (i,t))))

theorem transverse_negative (a : Transverse f k r) :
    evaluate (reflect regular) (f := f) (inr a) < 0 := by
  rcases a with (⟨⟨i,j⟩,h⟩ | ⟨i,j,b⟩ | ⟨i,t⟩)
  all_goals simp only [evaluate, reflect, regular, signed]
  all_goals first | (apply mul_neg_of_pos_of_neg f.axisWeight_pos; omega) | split <;> omega | omega

/-- Additional roots of a refinement are selected by `S`. -/
def Inversions (S : Set (Internal f k r)) :=
  {a : Positive f k r // Sum.elim (· ∈ S) (fun _ => True) a ∧ evaluate (reflect regular) a < 0}

def inversionsEquiv (S : Set (Internal f k r)) : Transverse f k r ≃ Inversions S where
  toFun a := ⟨inr a, trivial, transverse_negative a⟩
  invFun a := match a with
    | ⟨inl i,_,h⟩ => False.elim ((internal_positive i).not_gt h)
    | ⟨inr t,_⟩ => t
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨i | t, _, h⟩
    · exact False.elim ((internal_positive i).not_gt h)
    · rfl


/-- Absolute cocharacter coordinates. Each position has a left coordinate,
a reflected position for unitary groups and one possible central coordinate. -/
structure Torus (k r : ℕ) where
  x : Index k r → ℤ
  y : Index k r → ℤ
  z : ℤ

def includeSplit (x : Index k r → ℤ) : Torus k r := ⟨x, -x, 0⟩

def starAction (f : Family) (t : Torus k r) : Torus k r :=
  if f.unitary then ⟨-t.y, -t.x, -t.z⟩
  else if f = .outerD then ⟨t.x,t.y,-t.z⟩ else t

theorem star_split (f : Family) (x : Index k r → ℤ) :
    starAction f (includeSplit x) = includeSplit x := by
  cases f <;> simp [starAction, Family.unitary, includeSplit]

theorem star_twice (f : Family) : Function.Involutive (starAction (k := k) (r := r) f) := by
  intro t
  cases f <;> simp [starAction, Family.unitary]

/-- One absolute simple root of the rank-one subsystem over a transverse root. -/
def lift (t : Torus k r) : Transverse f k r → ℤ
  | inl p => t.x (inl p.val.1) +
      (if f.unitary then -t.y (inl p.val.2) else t.x (inl p.val.2))
  | inr (inl (i,j,b)) => t.x (inl i) +
      (if f.unitary && b then -t.y (inr j) else signed b (t.x (inr j)))
  | inr (inr (i,_)) => match f with
    | .outerD | .oddU => t.x (inl i) - t.z
    | .evenU => t.x (inl i) - t.y (inl i)
    | _ => f.axisWeight * t.x (inl i)

theorem restriction (a : Transverse f k r) (x : Index k r → ℤ) :
    lift (includeSplit x) a = evaluate x (f := f) (inr a) := by
  rcases a with (p | ⟨i,j,(_|_)⟩ | ⟨i,t⟩) <;> cases f <;>
    simp [lift, includeSplit, Family.unitary, Family.axisWeight, evaluate, signed]
  ring

def coord (i : Index k r) (j : Index k r) : ℤ := if j = i then 1 else 0

/-- Absolute coroot dual to the chosen lift. -/
def coroot : Transverse f k r → Torus k r
  | inl p => if f.unitary then ⟨coord (inl p.val.1), -coord (inl p.val.2), 0⟩
      else ⟨coord (inl p.val.1) + coord (inl p.val.2), 0, 0⟩
  | inr (inl (i,j,b)) => if f.unitary && b then ⟨coord (inl i), -coord (inr j), 0⟩
      else ⟨coord (inl i) + (if b then coord (inr j) else -coord (inr j)), 0, 0⟩
  | inr (inr (i,_)) => match f with
    | .outerD | .oddU => ⟨coord (inl i), 0, -1⟩
    | .evenU => ⟨coord (inl i), -coord (inl i), 0⟩
    | .oddSO => ⟨coord (inl i) + coord (inl i), 0, 0⟩
    | _ => ⟨coord (inl i), 0, 0⟩

theorem cartan_self (a : Transverse f k r) : lift (coroot a) a = 2 := by
  rcases a with (⟨⟨i,j⟩,h⟩ | ⟨i,j,(_|_)⟩ | ⟨i,t⟩)
  · change i < j at h
    cases f <;> simp [lift, coroot, Family.unitary, coord, h.ne, h.ne']
  all_goals cases f <;> simp [lift, coroot, Family.unitary, coord, signed, Family.axisWeight]
  exact Fin.elim0 t

/-- How the splitting field acts on the simple absolute roots of a rank-one Levi. -/
inductive Diagram
  | fixed | exchanged | linked
  deriving DecidableEq

def diagram (a : Transverse f k r) : Diagram :=
  let c := lift (starAction f (coroot a)) a
  if c = 2 then .fixed else if c = 0 then .exchanged else .linked

def Diagram.entry : Diagram → ℤ
  | fixed => 2
  | exchanged => 0
  | linked => -1

def pairType (f : Family) : Diagram := if f.unitary then .exchanged else .fixed

def axisType : Family → Diagram
  | .outerD => .exchanged
  | .oddU => .linked
  | _ => .fixed

def table : Transverse f k r → Diagram
  | inl _ | inr (inl _) => pairType f
  | inr (inr _) => axisType f

theorem cartan_star (a : Transverse f k r) :
    lift (starAction f (coroot a)) a = (table a).entry := by
  rcases a with (⟨⟨i,j⟩,h⟩ | ⟨i,j,(_|_)⟩ | ⟨i,t⟩)
  · change i < j at h
    cases f <;> simp [lift, starAction, coroot, Family.unitary, coord, h.ne, h.ne',
      table, pairType, Diagram.entry]
  all_goals cases f <;> simp [lift, starAction, coroot, Family.unitary, coord, signed,
    Family.axisWeight, table, pairType, axisType, Diagram.entry]
  exact Fin.elim0 t

theorem diagram_eq (a : Transverse f k r) : diagram a = table a := by
  unfold diagram
  rw [cartan_star]
  cases table a <;> decide

/-- Stabilizer of the chosen simple absolute root for a quadratic splitting character. -/
theorem stabilizer {Γ : Type*} (χ : Γ → Bool) (g : Γ) (a : Transverse f k r) :
    (∀ t, lift (if χ g then starAction f t else t) a = lift t a) ↔
      χ g = false ∨ diagram a = .fixed := by
  cases h : χ g
  · simp
  simp only [Bool.true_eq_false, false_or, ↓reduceIte]
  constructor
  · intro hfix
    unfold diagram
    rw [hfix, cartan_self]
    rfl
  intro ha t
  rw [diagram_eq] at ha
  rcases a with (p | ⟨i,j,b⟩ | ⟨i,u⟩) <;> cases f <;>
    simp_all [table, pairType, axisType, Family.unitary, lift, starAction]
  ring

theorem linked_sum (a : Transverse f k r) (ha : diagram a = .linked) (t : Torus k r) :
    ∃ i : Fin k, lift t a + lift (starAction f t) a = t.x (inl i) - t.y (inl i) := by
  rw [diagram_eq] at ha
  rcases a with (p | q | ⟨i,u⟩) <;> cases f <;>
    simp [table, pairType, axisType, Family.unitary] at ha
  exact ⟨i, by simp [lift, starAction, Family.unitary]; ring⟩


section Products

variable {A : Type*} [CommMonoid A]

/-- The whole multiplicity calculation, retaining independent values at the three diagrams. -/
theorem prod_diagram (f : Family) (k r : ℕ) (v : Diagram → A) :
    ∏ a : Transverse f k r, v (diagram a) =
      v (pairType f) ^ (k*(k-1)/2 + k*(r*2)) * v (axisType f) ^ (k*f.axes) := by
  simp only [diagram_eq, Fintype.prod_sum_type, table, Finset.prod_const,
    Finset.card_univ, card_strict, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    pow_add, mul_assoc]

variable (S : Set (Internal f k r))

noncomputable instance : Fintype (Inversions S) := Fintype.ofEquiv _ (inversionsEquiv S)

def inversionType (a : Inversions S) : Diagram := diagram ((inversionsEquiv S).symm a)

theorem prod_inversions (v : Diagram → A) :
    ∏ a : Inversions S, v (inversionType S a) = ∏ a : Transverse f k r, v (diagram a) := by
  exact Fintype.prod_equiv (inversionsEquiv S).symm _ _ (fun _ => rfl)

end Products

variable {A : Type*} [CommGroup A]

/-- The three factors for the base field and one quadratic extension. -/
def rankOne (base quad : A) : Diagram → A
  | .fixed => base
  | .exchanged => quad
  | .linked => quad^2 * base⁻¹

noncomputable def weyl (S : Set (Internal f k r)) (base quad : A) : A :=
  ∏ a : Inversions S, rankOne base quad (inversionType S a)

theorem weyl_refine (S T : Set (Internal f k r)) (base quad : A) :
    weyl S base quad = weyl T base quad := by
  unfold weyl
  rw [prod_inversions, prod_inversions]

/-- The exponent of the quadratic Langlands constant. -/
def exponent (f : Family) (k r : ℕ) : ℕ :=
  match f with
  | .outerD => k
  | .evenU => k * f.residual r + k * (k-1) / 2
  | .oddU => k * f.residual r + k * (k+1) / 2
  | _ => 0

theorem weyl_eq (S : Set (Internal f k r)) (quad : A) :
    weyl S 1 quad = quad ^ exponent f k r := by
  unfold weyl
  rw [prod_inversions, prod_diagram]
  cases f <;> simp [exponent, Family.residual, axisType, pairType, Family.unitary,
    Family.axes, rankOne, ← pow_mul, ← pow_add]
  · congr 1
    ring
  · congr 1
    rw [Nat.mul_add k (2*r) 1, Nat.mul_add k k 1, Nat.mul_sub, mul_one, mul_comm r 2]
    have := Nat.le_mul_self k
    omega

end Langlands.Endoscopy.ClassicalReflection
