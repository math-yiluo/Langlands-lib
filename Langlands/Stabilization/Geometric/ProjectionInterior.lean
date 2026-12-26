import Langlands.AlgebraicGeometry.PointTopology.Affine
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic

/-! # A hypersurface containing the noninterior points of a projection image -/

open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

/-- Over a complete nontrivially normed field of characteristic zero, the points
of the image outside its interior are contained in the zero locus of a single
nonzero element of the base domain. -/
def ProjectionInteriorStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (A : Type v) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra K A]
    (B : Type w) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FiniteType A B],
    let π := AlgPoint.precomp (S := K) (IsScalarTower.toAlgHom K A B)
    ∃ t : A, t ≠ 0 ∧ ∀ x ∈ Set.range π, x t ≠ 0 → x ∈ interior (Set.range π)

end Langlands.Stabilization.Geometric
