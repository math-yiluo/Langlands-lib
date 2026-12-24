import Langlands.Stabilization.Geometric.Descent.GlobalDescendant
import Langlands.Stabilization.Geometric.Descent.Induction

/-! # Strict dimension decrease for a noncentral descendant -/

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

/-- A noncentral quotient point forces strict decrease of the derived dimension
for the global group modelling its neutral centralizer preimage. -/
def DescendantDimensionStatement : Prop :=
  RationalComponentRatioStatement.{u} →
  ∀ (F : Type u) [Field F] [NumberField F] (G Q H : GlobalKGroup F)
    (q : GlobalCentralExtension G Q) (i : G.Index) (s : (G.component i).points) (l : H.Index),
    GlobalDescendant q s H l → ¬ CentralSection (rationalPoints.map (q.map i) s) →
      StrictlySmaller H G

end Langlands.Stabilization.Geometric.Descent
