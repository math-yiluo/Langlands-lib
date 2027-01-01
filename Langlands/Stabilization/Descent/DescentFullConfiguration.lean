import Langlands.Stabilization.Descent.DescentGeometry

/-! # Full activity in the equality cases of the descent bound -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent.DescentGeometry

open Global GeometricCoefficients StableParameters
open Endoscopy.Nonstandard Nonstandard

/-- All absolute roots restrict to roots of type 1, and the signed first
system of the triple meets every twist orbit. -/
def FullConfiguration {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Input F V} {P : A.Parameters} {p : Pair P.source} {G B : Pinned F}
    {T : Triple G B} (W : Row P p T) : Prop :=
  ∀ a : W.frame.T.OrbitRoot, (¬ a.toRoot.Long ∧ ¬ a.toRoot.Short) ∧
    ∃ j, ∃ n : ℤ, (W.twist ^ n) (W.ambient j) = a

end Langlands.Stabilization.Descent.DescentGeometry
