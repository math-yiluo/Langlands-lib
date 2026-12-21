import Langlands.GroupScheme.SpecialLinearBinaryRootGroups
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.PointRigidity
import Langlands.GroupScheme.Reductive.Semisimple

/-! # The rational quarter turn and a nontrivial unipotent in the second factor -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

variable (R : Type u) [CommRing R]

/-- The quarter turn, in the convention with a positive upper right entry. -/
def rotation : SL(2, R) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- Upper transvection with parameter one. -/
def shear : SL(2, R) := Matrix.SpecialLinearGroup.transvection
  (show (0 : Fin 2) ≠ 1 by decide) 1

/-- The split group over the base ring. -/
abbrev factor := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of R)

/-- The Cartesian product of the two group schemes. -/
abbrev group := factor R ⊗ factor R

/-- Matrix coordinates on sections of the product. -/
def coordinates : rationalPoints (group R) ≃* SL(2, R) × SL(2, R) :=
  (productPointsEquiv (factor R) (factor R) _).trans
    ((rationalMatrixEquiv R).prodCongr (rationalMatrixEquiv R))

/-- The semisimple section in the first factor. -/
def c : rationalPoints (group R) := (coordinates R).symm (rotation R, 1)

/-- The unipotent section in the second factor. -/
def u : rationalPoints (group R) := (coordinates R).symm (1, shear R)

/-- The section to which geometric descent applies in characteristic zero. -/
def gamma : rationalPoints (group R) := (coordinates R).symm (rotation R, shear R)

/-- The group is semisimple. The displayed product is a commuting Jordan
factorization of a nonsemisimple point, with noncentral semisimple part. -/
def JordanStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k],
    IsSemisimple (group k) ∧ c k * u k = gamma k ∧ Commute (c k) (u k) ∧
    c k ^ 4 = 1 ∧ c k ∉ Subgroup.center (rationalPoints (group k)) ∧
    SemisimplePoint.IsSemisimple (c k) ∧ u k ≠ 1 ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation (group k) n),
      IsNilpotent ((ρ.rationalMatrix (u k) : Matrix n n k) - 1)) ∧
    ¬ SemisimplePoint.IsSemisimple (gamma k)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
