import Langlands.Stabilization.Geometric.UnipotentContraction
import Langlands.Stabilization.Geometric.UnipotentLifts

/-! # The identity semisimple class in a product of orbital classes -/

open Langlands.Global

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- Restriction of the unipotent support, its converse for elliptic products,
and their consequences for rational lifts and indexed products. -/
def UnipotentProductSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S),
    (∀ c k, Y.D.orbital (Y.P.productClass c k) ∈ Y.D.Γunip → A.D.orbital c ∈ A.D.Γunip) ∧
    (∀ c k, Y.D.orbital (Y.P.productClass c k) ∈ Y.D.Γell → A.D.orbital c ∈ A.D.Γunip →
      Y.D.orbital (Y.P.productClass c k) ∈ Y.D.Γunip) ∧
    (∀ {B : Type t} (Q : Y.SplitLifts B) (y : B), A.D.orbital (Q.original y) ∈ A.D.Γunip) ∧
    (Y.EllipticInputs → Y.IdentityProducts)

end Langlands.Stabilization.Geometric
