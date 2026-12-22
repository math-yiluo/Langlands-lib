import Langlands.Stabilization.Geometric.InvariantLevel

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- A finite family projected to the elliptic coefficients at the enlarged
set of places gives finite rows. Contracting the rows with an arbitrary
restriction amounts to summing over the original family. -/
def ProjectedRowStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    {B : Type t} [Fintype B] (c : B → A.ζ.OrbitalClass A.V)
    (d : B → A.Z.unramifiedClasses A.V S) (a : B → ℂ)
    (l : A.D.Γ → ℂ) (R : A.Z.unramifiedClasses A.V S → ℂ),
    Y.C.EllipticInputs →
    (∀ e, l e ≠ 0 → ∀ k, Y.C.aEll (Y.I.product e k) =
      ∑ b with Y.D.orbital (Y.P.productClass (c b) (d b)) = Y.I.product e k, a b) →
    (∀ e, l e ≠ 0 → Y.FiniteRow R e ∧
      Y.row R e = ∑ b with A.D.orbital (c b) = e, a b * R (d b)) ∧
    (Function.support (fun e => l e * Y.row R e)).Finite ∧
    (∑ᶠ e, l e * Y.row R e) = ∑ b, l (A.D.orbital (c b)) * (a b * R (d b))

end Langlands.Stabilization.Geometric
