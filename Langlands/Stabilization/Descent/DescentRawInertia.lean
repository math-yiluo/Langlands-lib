import Langlands.Stabilization.Descent.DescentRawTransport
import Langlands.Stabilization.Descent.LevelComparison

/-! # The inertia calculation before and after positive adjustment -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentRefinement

universe u

namespace DescentGeometry

/-- Localization of the presentations, signed root tests and reflections
along the closure embedding belonging to the given input. -/
structure RootRestriction {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Input F V} {P : A.Parameters} (U : P.Outside) (v : FinitePlace F) where
  torus : P.source.T →* (U.target v).T
  origin : P.source.E → (U.target v).E
  present : ∀ t e, (U.target v).present (torus t) (origin e) =
    (U.restriction v).torus (P.source.present t e)
  roots : P.source.Root ≃ (U.target v).Root
  norm : ∀ a t, ((U.target v).norm (roots a) (torus t)).val =
    (Spec.preimage (A.X.base.G.localization (.inr v)).closure.embed.left).hom
      (P.source.norm a t).val
  typeThree : ∀ a, (U.target v).typeThree (roots a) ↔ P.source.typeThree a
  reflection : ∀ a, (U.target v).reflection (roots a) = (U.restriction v).weyl
    (P.source.reflection a)

/-- Localization of the endoscopic torus map up to a single local Weyl
element. The extra inner term uses the identity change. -/
def NormSquare {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} (L : E.P.OutsideChanges E.R) (j : E.Index)
    (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V) : Prop :=
  match j with
  | .inl i =>
    let r := (E.R E.i).restriction v
    let l := (E.R (E.S.child E.i i).val).restriction v
    l.restrict = r.restrict ∧ Function.Injective r.torus ∧
      ∃ w, ∀ m, (L.norm E.i i v h).torus (l.torus m) =
        ((E.R E.i).target v).act w (r.torus ((E.P.norm E.i i).torus m))
  | .inr _ => True

/-- Agreement with the transported change at this particular representative. -/
def Transported {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} (K : E.Torus) (t : K.T) : Prop :=
  ∃ w, ∃ r : Transport E (K.q t) w, K.raw t = r.change.onPair

end DescentGeometry

open DescentGeometry

/-- The root comparison reflects the connected Weyl subgroup. At an
admissible summand, inertia is trivial on the child cocycle, endoscopic
shift, transported raw value and positively adjusted value. -/
def DescentRawInertiaStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Input F V} {P : A.Parameters} (U : P.Outside) (v : FinitePlace F),
    RootRestriction U v → ∀ m a,
      (U.restriction v).weyl a ∈ (U.target v).central ((U.restriction v).torus m) ↔
        a ∈ P.source.central m) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} (y : K.Triple p)
    (L : E.P.OutsideChanges E.R), Function.Injective E.C.act → Transported K y.1 →
    ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
      RootRestriction (E.R (E.child (K.q y.1)).val) v → NormSquare L (K.q y.1) v h →
      ∀ σ ∈ Endoscopy.Global.inertia v,
        let γ := ((E.R E.i).restriction v).restrict σ
        y.2.val.omega γ = 1 ∧ (original E (K.q y.1)).shift γ = 1 ∧
        (K.raw y.1 y.2.val).omega γ = 1 ∧ p.omega γ = 1

end Langlands.Stabilization.Descent
