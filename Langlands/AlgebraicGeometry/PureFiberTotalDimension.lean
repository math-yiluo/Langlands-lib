import Langlands.AlgebraicGeometry.SchemePureDimensionFibers
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Total dimension and pure-dimensional fibres over a field -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.SchemeFiberGeometry

/-- Dimension formula for the closure of a point and its image, using the
actual residue-field fibre. The second term measures the closure of the point
in that fibre. -/
def PointClosureFiberDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X S : Scheme.{u}) (p : S ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ S), LocallyOfFiniteType p → LocallyOfFiniteType f →
    ∀ x : X, topologicalKrullDim (closure ({x} : Set X)) =
      topologicalKrullDim (closure ({f x} : Set S)) +
      topologicalKrullDim (closure ({f.asFiber x} : Set (f.fiber (f x))))

/-- For a surjective morphism between finite type schemes over a field with
pure `d`-dimensional fibres, the total dimension is the base dimension plus `d`.
Surjectivity rules out vacuous purity of empty fibres. -/
def PureFiberTotalDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X S : Scheme.{u}) (p : S ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ S) (d : ℕ), LocallyOfFiniteType p → QuasiCompact p →
    LocallyOfFiniteType f → QuasiCompact f → Surjective f → HasPureDimensionFibers d f →
    topologicalKrullDim X = topologicalKrullDim S + (d : WithBot ℕ∞)

/-- The pointwise dimension formula and its global consequence in the
nonempty pure-fibre case of Ngô's 7.3.1. -/
def PureFiberDimensionFormulaStatement : Prop :=
  PointClosureFiberDimensionStatement.{u} ∧ PureFiberTotalDimensionStatement.{u}

end Langlands.AlgebraicGeometry.SchemeFiberGeometry

open Langlands.AlgebraicGeometry.SchemeFiberGeometry
