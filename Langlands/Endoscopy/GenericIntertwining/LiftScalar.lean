import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Scalar factors in the cocycle for normalized left translation -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Pointwise

universe u r t x d

namespace LiftScalar

/-- Two consecutive changes of positive systems, read in a common
additive group. The second inversion set is pulled back by `w₁`. -/
structure Path (V : Type u) [AddCommGroup V] [DecidableEq V] where
  P₁ : Finset V
  P₂ : Finset V
  P₃ : Finset V
  disj₁ : Disjoint P₁ (-P₁)
  disj₂ : Disjoint P₂ (-P₂)
  disj₃ : Disjoint P₃ (-P₃)
  w₁ : V →+ V
  w₂ : V →+ V
  maps₁ : ∀ β ∈ P₁ ∪ -P₁, w₁ β ∈ P₂ ∪ -P₂
  maps₂ : ∀ β ∈ P₂ ∪ -P₂, w₂ β ∈ P₃ ∪ -P₃

namespace Path

variable {V : Type u} [AddCommGroup V] [DecidableEq V] (P : Path V)

def first := (P.P₁ ∪ -P.P₁).filter fun β => β ∈ P.P₁ ∧ -P.w₁ β ∈ P.P₂

def second := (P.P₁ ∪ -P.P₁).filter fun β => P.w₁ β ∈ P.P₂ ∧ -P.w₂ (P.w₁ β) ∈ P.P₃

def direct := (P.P₁ ∪ -P.P₁).filter fun β => β ∈ P.P₁ ∧ -P.w₂ (P.w₁ β) ∈ P.P₃

/-- The roots of sign pattern `+,-,+`. -/
def returning := (P.P₁ ∪ -P.P₁).filter fun β =>
  β ∈ P.P₁ ∧ -P.w₁ β ∈ P.P₂ ∧ P.w₂ (P.w₁ β) ∈ P.P₃

end Path

/-- A rank-one factor. `perm` denotes the induced trivial class from `Fₐ`.
The unitary case adds the induced quadratic character and the extension
constant for `Eₐ`. -/
inductive RankOne (D : Type d) where
  | sl (perm : D) (base : ℂˣ)
  | su (perm sign : D) (base quadratic : ℂˣ)

namespace RankOne

variable {D : Type d} [AddCommGroup D]

/-- The contribution of a reduced root to the product defining `λ(w)`. -/
def factor : RankOne D → ℂˣ
  | .sl _ b => b
  | .su _ _ b c => c ^ 2 * b⁻¹

/-- The class of the pinned Weil action, including the double root. -/
def pinned : RankOne D → D
  | .sl p _ => p
  | .su p s _ _ => p + s + s

/-- Extension-constant and determinant laws at a lift of `-1`. -/
def Laws (det : D →+ Additive ℂˣ) : RankOne D → Prop
  | .sl p b => b ^ 2 = (det p).toMul
  | .su p s b c => b ^ 2 = (det p).toMul ∧ b ^ 4 = 1 ∧ c ^ 4 = 1 ∧ (det s).toMul ^ 2 = 1

end RankOne

/-- The two root systems in Appendix A.6 and their local factors.
`V` indexes the dual Levi weights, `R` the reduced relative roots, `D`
the additive group of Weil classes. All factors use first-source indices. -/
structure Factors (V : Type u) (R : Type r) (D : Type d)
    [AddCommGroup V] [DecidableEq V] [AddCommGroup R] [DecidableEq R] where
  dual : Path V
  reduced : Path R
  epsilon : V → ℂˣ
  rank : R → RankOne D

variable {V : Type u} {R : Type r} {T : Type t} {X : Type x} {D : Type d}
  [AddCommGroup V] [DecidableEq V] [AddCommGroup R] [DecidableEq R]
  [AddCommGroup T] [AddCommGroup X] [AddCommGroup D]

namespace Factors

variable (F : Factors V R D)

/-- The multiplier `λ⁻¹ ε` for a pair of inversion sets. -/
def multiplier (B : Finset V) (A : Finset R) : ℂˣ :=
  (∏ a ∈ A, (F.rank a).factor)⁻¹ * ∏ β ∈ B, F.epsilon β

abbrev first := F.multiplier F.dual.first F.reduced.first
abbrev second := F.multiplier F.dual.second F.reduced.second
abbrev direct := F.multiplier F.dual.direct F.reduced.direct

end Factors

/-- Determinant data on the dual Levi. `x` is the cocharacter for the lift
product in the split central lattice `X`, embedded in the ambient lattice
`T`. `character` evaluates the dual character on the Levi part of the
parameter at a reciprocity lift of `-1`. -/
structure Comparison (V : Type u) (T : Type t) (X : Type x) (D : Type d)
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup D] where
  embed : X →+ T
  inj : Function.Injective embed
  x : X
  coroots : Finset T
  restrict : T → V
  weight : V → X
  character : X →+ Additive ℂˣ
  det : D →+ Additive ℂˣ
  parameter : V → D
  pinned : V → D

/-- Root, parameter and local-factor hypotheses for the scalar comparison.
The two decompositions of the pinned Weil module are compared as classes. -/
structure Compatible (F : Factors V R D) (C : Comparison V T X D) : Prop where
  lift : C.embed C.x = ∑ α ∈ C.coroots, α
  maps : ∀ α ∈ C.coroots, C.restrict α ∈ F.dual.returning
  weights : ∀ β ∈ F.dual.returning,
    C.embed (C.weight β) = ∑ α ∈ C.coroots.filter (fun α => C.restrict α = β), α
  tate : ∀ β ∈ F.dual.returning,
    F.epsilon β * F.epsilon (-β) = (C.det (C.parameter β)).toMul
  split : ∀ β ∈ F.dual.returning,
    C.det (C.parameter β) = C.character (C.weight β) + C.det (C.pinned β)
  decompose : (∑ β ∈ F.dual.returning, C.pinned β) =
    ∑ a ∈ F.reduced.returning, (F.rank a).pinned
  even : ∀ a ∈ F.reduced.returning, (F.rank (-a)).factor = (F.rank a).factor
  rank_laws : ∀ a ∈ F.reduced.returning, (F.rank a).Laws C.det

end LiftScalar

open LiftScalar

/-- Conditional scalar identity in the proof of AGIKMS, Lemma A.6.1. -/
def LiftScalarStatement : Prop :=
  ∀ {V : Type u} {R : Type r} {T : Type t} {X : Type x} {D : Type d}
    [AddCommGroup V] [DecidableEq V] [AddCommGroup R] [DecidableEq R]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup D]
    (F : Factors V R D) (C : Comparison V T X D), Compatible F C →
    F.first * F.second = F.direct * (C.character C.x).toMul

end Langlands.Endoscopy.GenericIntertwining
