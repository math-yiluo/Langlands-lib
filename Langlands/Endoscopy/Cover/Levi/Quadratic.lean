import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.EllipticSL2.SchemeStatement
import Langlands.Stabilization.Geometric.MultipleHom

/-! # The quadratic norm-one torus as a genuinely twisted Levi of SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric (IsLeviIn)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2

universe u

/-- Over a field of characteristic zero the quadratic multiplication torus in
SL₂ is nonsplit and is a Levi only after extension. The quadratic field itself
suffices, both for splitting the torus and for realizing the Levi factor. -/
def GeometryStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)],
    let E := Extension d
    let B := GroupScheme.baseChange (algebraBaseMap F E)
    IsTwistedLevi (schemeEmbed d) ∧
      IsSplitTorus (B.obj (schemeTorus d).toGrp) ∧
      IsLeviIn (B.map (schemeEmbed d)) ∧
      ¬ IsSplitTorus (schemeTorus d).toGrp ∧ ¬ IsLeviIn (schemeEmbed d)

end Langlands.Endoscopy.Cover.QuadraticLevi
