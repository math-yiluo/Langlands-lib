import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.AlgebraicGeometry.PointTopology.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Approximation by algebraic points at a place of a number field -/

open CategoryTheory AlgebraicGeometry Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Geometric

/-- Every nonempty analytic open set in the local points of a smooth affine scheme
contains a point coming from the chosen algebraic closure after comparison in the
algebraic closure of the completion. -/
def LocalAlgebraicPointDensityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (c : ClosureMap F (AtPlace F v))
    (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left] [Smooth X.hom]
    (W : Set (RingPoint F X (AtPlace F v))), IsOpen W → W.Nonempty →
    ∃ x ∈ W, ∃ y : barSpec F ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (AtPlace F v) (AlgebraicClosure (AtPlace F v)))) ≫
        x.left = c.embed.left ≫ y.left

end Langlands.Stabilization.Geometric
