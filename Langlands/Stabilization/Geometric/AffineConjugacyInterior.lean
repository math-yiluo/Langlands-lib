import Langlands.GroupScheme.AffinePointTopology
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! # Almost-everywhere openness along a unipotent group -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- On a translate of a unipotent group, almost every parameter mapping into a
specified rational conjugacy class is interior to its inverse image. -/
def AffineConjugacyInteriorStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [LocallyCompactSpace K] [SecondCountableTopology K] [CharZero K]
    [Algebra F K] (U G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine U.X.left] [Smooth U.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (j : U ⟶ G) (x y : G.affinePoints (CommAlgCat.of F K)),
    ConnectedSpace U.X.left → IsUnipotent U →
    letI : TopologicalSpace (U.affinePoints (CommAlgCat.of F K)) :=
      U.affinePointsTopologicalSpace (CommAlgCat.of F K)
    ∀ [MeasurableSpace (U.affinePoints (CommAlgCat.of F K))]
      [BorelSpace (U.affinePoints (CommAlgCat.of F K))]
      (du : Measure (U.affinePoints (CommAlgCat.of F K))) [SigmaFinite du]
      [Measure.IsMulLeftInvariant du],
      let S := {z : U.affinePoints (CommAlgCat.of F K) |
        IsConj (x * U.affinePointsTarget j (CommAlgCat.of F K) z) y}
      ∀ᵐ z ∂du, z ∈ S → z ∈ interior S

end Langlands.Stabilization.Geometric
