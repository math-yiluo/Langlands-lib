import Langlands.Stabilization.Descent.DescentPinnedInertia
import Langlands.Stabilization.Descent.DescentRawInertia
import Langlands.Stabilization.Descent.DescentRowPrimes

/-! # The original set of places for the two descended covers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentRefinement TwistedElliptic
open Endoscopy.Nonstandard Nonstandard DescentGeometry

universe u

/-- At the selected representative the outside charts compare the child
roots and the endoscopic torus maps at every omitted finite place. -/
def DescentGeometry.OutsideComparison {F : Type} [Field F] [NumberField F]
    {V : Finset (Place F)} {E : Expansion.{u} F V} (L : E.P.OutsideChanges E.R)
    (K : E.Torus) (t : K.T) : Prop :=
  Transported K t ∧ ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    Nonempty (RootRestriction (E.R (E.child (K.q t)).val) v) ∧ NormSquare L (K.q t) v h

/-- Inertia on the character lattice of the original quasi-split torus
of the frame, before applying any parameter cocycle. -/
def DescentGeometry.Row.TorusInertia {F : Type} [Field F] [NumberField F]
    {V : Finset (Place F)} {A : Input F V} {P : A.Parameters} {p : Pair P.source}
    {G B : Pinned F} {T : Triple G B} (R : Row P p T) (v : FinitePlace F) : Prop :=
  ∀ σ ∈ Endoscopy.Global.inertia v, ∀ χ,
    EndoscopicTorus.galCh R.frame.T.R.T ((A.X.base.G.localization (.inr v)).closure.res σ) χ = χ

/-- MW VII.5.9 on the same summand and with the same set of places.
The two models have the completed groups of the supplied triple as
generic fibres. -/
def DescentGoodPlacesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} (y : K.Triple p)
    {G B : Pinned F} (T : Triple G B) (R : Row (E.P.data E.i) p T),
    R.Realized → R.raw = K.raw y.1 y.2.val →
    ∀ L : E.P.OutsideChanges E.R, OutsideComparison L K y.1 →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
      AmbientPrime (E.S.input E.i).X v ∧ R.TorusInertia v) →
    Nonstandard.GoodPlaces T V ∧
      ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → HasModel G v ∧ HasModel B v

end Langlands.Stabilization.Descent
