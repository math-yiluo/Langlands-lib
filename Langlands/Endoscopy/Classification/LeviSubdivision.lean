import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Sigma

/-! # The Levi signs for a subdivision of endoscopic faces -/

noncomputable section
namespace Langlands.Endoscopy.LeviSubdivision
open Module
open scoped Classical
universe p q w

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := Space d →ₗ[ℝ] ℝ

/-- Two points give the same cell when every hyperplane gives the same sign. -/
def SameCell {d : ℕ} (roots : List (Form d)) (x y : Space d) : Prop :=
  ∀ a ∈ roots, (a x < 0 ↔ a y < 0) ∧ (0 < a x ↔ 0 < a y)

/-- Start with the subspace of the endoscopic face, then impose the ambient
root equations which hold at the point. -/
def cellSpace {d : ℕ} (x : Space d) (L : Submodule ℝ (Space d)) :
    List (Form d) → Submodule ℝ (Space d)
  | [] => L
  | a :: as => cellSpace x (if a x = 0 then L ⊓ LinearMap.ker a else L) as

/-- The labels parametrize precisely the nonempty cells of a relatively open
convex set. The dimension of the cell with label `i` is `rank i`. -/
structure Subdivision (I : Type*) (rank : I → ℕ) (dimension : ℕ) where
  d : ℕ
  L : Submodule ℝ (Space d)
  U : Set (Space d)
  isOpen : IsOpen U
  convex : Convex ℝ U
  nonempty : ∃ x ∈ L, x ∈ U
  dimension_eq : finrank ℝ L = dimension
  roots : List (Form d)
  point : I → Space d
  mem : ∀ i, point i ∈ L ∧ point i ∈ U
  covers : ∀ x ∈ L, x ∈ U → ∃ i, SameCell roots x (point i)
  unique : ∀ i j, SameCell roots (point i) (point j) → i = j
  rank_eq : ∀ i, finrank ℝ (cellSpace (point i) L roots) = rank i

/-- Rows for ambient parabolics `P`, with one entry per admissible Weyl
class and a standard parabolic of the endoscopic group at each entry. -/
structure Rows (P : Type p) (Q : Type q) where
  Weyl : P → Type w
  [finite : ∀ i, Fintype (Weyl i)]
  target : ∀ i, Weyl i → Q
  ambient : P → ℕ
  endoscopic : Q → ℕ

attribute [instance] Rows.finite

namespace Rows
variable {P : Type p} {Q : Type q} (R : Rows.{p,q,w} P Q)

abbrev Fibre (j : Q) := {z : Σ i, R.Weyl i // R.target z.1 z.2 = j}

/-- Verify the face parametrization separately for each endoscopic parabolic. -/
def Geometric : Prop :=
  ∀ j : Q, Nonempty (Subdivision (R.Fibre j) (fun z => R.ambient z.val.1) (R.endoscopic j))

/-- The coefficient of one endoscopic parabolic in the signed ambient sum. -/
def Signs [Fintype P] : Prop :=
  ∀ j : Q, ∑ i : P, (-1 : ℂ) ^ R.ambient i *
    ((Finset.univ.filter fun z => R.target i z = j).card : ℂ) = (-1 : ℂ) ^ R.endoscopic j

/-- The same comparison evaluated with arbitrary complex weights. -/
def Weighted [Fintype P] [Fintype Q] : Prop :=
  ∀ b : Q → ℂ, ∑ i : P, (-1 : ℂ) ^ R.ambient i * ∑ z, b (R.target i z) =
    ∑ j : Q, (-1 : ℂ) ^ R.endoscopic j * b j

end Rows

/-- Geometric sufficient conditions for the coefficient and summation formulas
of Xu, Appendix A, Proposition A.1. -/
def LeviSignStatement : Prop :=
  ∀ {P : Type p} {Q : Type q} [Fintype P] [Fintype Q] (R : Rows.{p,q,w} P Q),
    (R.Geometric → R.Signs) ∧ (R.Signs ↔ R.Weighted)

end Langlands.Endoscopy.LeviSubdivision
