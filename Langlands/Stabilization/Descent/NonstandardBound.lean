import Langlands.Stabilization.Descent.NonstandardPlaces

/-! # Reading the induction integer of MW III.6.1 from the scales -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open scoped Classical

namespace Bound

/-- The five cases on p. 376, in order from the first group to the second. -/
inductive Kind
  | identity
  | BC (n : ℕ)
  | CB (n : ℕ)
  | F4
  | G2

def Kind.cost : Kind → ℕ
  | .identity => 0
  | .BC n => (n + 1) * (2 * n + 1)
  | .CB n => 4 * n ^ 2 - 1
  | .F4 => 78
  | .G2 => 28

variable {ι : Type*} (b : ι → ℚ)

/-- The two simple-coroot scales up to a common positive factor. -/
def TwoScales (n m : ℕ) (r : ℚ) : Prop :=
  Nat.card ι = n ∧ ∃ a : ℚ, 0 < a ∧ (∃ i, b i = a) ∧
    (∀ i, b i = a ∨ b i = r * a) ∧ Nat.card {i // b i = r * a} = m

def Profile : Kind → Prop
  | .identity => ∀ i j, b i = b j
  | .BC n => 2 ≤ n ∧ TwoScales b n 1 2
  | .CB n => 2 ≤ n ∧ TwoScales b n (n - 1) 2
  | .F4 => TwoScales b 4 2 2
  | .G2 => TwoScales b 2 1 3

/-- Count the simple scales strictly above the minimum and detect the
ratio three separately. The calculation is used on the listed profiles. -/
def cost : ℕ :=
  let m := Nat.card {i // ∃ j, b j < b i}
  let n := Nat.card ι
  if m = 0 then 0
  else if ∃ i j, 2 * b i < b j then 28
  else if m = 1 then (n + 1) * (2 * n + 1)
  else if m + 1 = n then 4 * n ^ 2 - 1
  else 78

variable {F : Type} [Field F] {A B : Pinned F}

abbrev Vertex (B : Pinned F) := ↥B.datum.base.support

def component (i : Vertex B) : Set (Vertex B) :=
  {j | Relation.EqvGen (fun x y : Vertex B => B.datum.datum.pairing x.val y.val ≠ 0) i j}

/-- Number of distinct Galois translates of a connected diagram. -/
def degree (i : Vertex B) : ℕ :=
  Nat.card ↥(Set.range fun σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F =>
    (fun j : Vertex B => (B.pin.galoisAction σ).indexEquiv j.val) '' component i)

def scales (T : Triple A B) (i : Vertex B) (j : component i) : ℚ := T.b j.val.val

/-- Agreement of the scale patterns and component orbit lengths with a
finite list of quasi-elementary factors. Zero-cost factors may be empty. -/
def Describes (T : Triple A B) {L : Type} (k : L → Kind) (d : L → ℕ) : Prop :=
  (∀ i : Vertex B, ∃ l, Profile (scales T i) (k l) ∧ degree i = d l) ∧
  (∀ l, (k l).cost = 0 ∨ ∃ i : Vertex B, Profile (scales T i) (k l) ∧ degree i = d l)

end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Component formula for the induction parameter of VI.5.8. -/
def inductionBound {F : Type} [Field F] {A B : Pinned F} (T : Triple A B) : ℕ :=
  Finset.univ.sup fun i : Vertex B => degree i * cost (scales T i)

def NonstandardBoundStatement : Prop :=
  (∀ {ι : Type} [Finite ι] (b : ι → ℚ) (k : Kind), Profile b k → cost b = k.cost) ∧
  (∀ {ι κ : Type} (b : ι → ℚ) (c : κ → ℚ) (e : ι ≃ κ) (r : ℚ),
    0 < r → (∀ i, c (e i) = r * b i) → cost b = cost c) ∧
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B)
    (L : Type) [Fintype L] (k : L → Kind) (d : L → ℕ), Describes T k d →
    inductionBound T = Finset.univ.sup fun l => d l * (k l).cost

end Langlands.Stabilization.Descent.Nonstandard
