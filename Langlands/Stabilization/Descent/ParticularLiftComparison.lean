import Langlands.Stabilization.Descent.ParticularLift
import Langlands.Stabilization.Descent.ParameterCoordinates

/-! # From the geometric norm roots to the central lift comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot GeometricCoefficients StableParameters

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- The parent coinvariants identified with the geometric torus of the child. -/
structure ConormChart (T : EndoscopicTorus L)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) where
  e : geometric T.coinv ≅ geometric S
  w : T.Target ≃* Adelic.Points S (AlgebraicClosure F)
  points : ∀ x, TorusResolution.atGeom (CommGroupScheme.groupHom e.hom) x = w x

/-- Transport the character contravariantly and the cocharacter covariantly. -/
def ConormChart.Realizes {T : EndoscopicTorus L}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (c : ConormChart T S)
    {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (i : S.toGrp ⟶ H) (R : Pairs T.coinv) : Prop :=
  ∀ p, p ∈ R ↔ (c.e.inv ≫ p.1, p.2 ≫ c.e.hom) ∈ pairs hH i

namespace ParticularLift

/-- An actual parameter presentation, retaining the identification used in
the system. -/
structure Framed (X : Triplet F) (C : Coordinates F) where
  chart : QuasiSplitChart F
  frame : MW.Frame chart
  inner : TwistedInnerForm X.twist chart
  model : PrenormParameters.Model frame inner
  source : C = model.coords

variable {X Y : Triplet F} {C B : Coordinates F}

def Framed.read (A : Framed X C) (m : C.Mu) : A.frame.T.Target :=
  cast (congrArg Coordinates.Mu A.source) m

def Framed.write (A : Framed X C) (x : A.frame.T.Target) : C.Mu :=
  cast (congrArg Coordinates.Mu A.source.symm) x

/-- Compatibility of the given change with the untwisted child torus
and its chosen origin. The geometric endoscopic roots are taken at the
trivial dual character. -/
structure Aligned (A : Framed X C) (D : Framed Y B) (f : Change B C) where
  c : ConormChart A.frame.T D.frame.T.R.T
  ordinary : D.frame.T.twistT = Iso.refl _
  roots : c.Realizes D.chart.quasiSplit.isConnectedReductive D.frame.T.R.t
    (A.frame.T.endoPairs 1)
  z : PrenormParameters.centre D.frame
  change : ∀ x : A.frame.T.Target,
    A.read (f.torus (D.write (D.frame.T.conorm (c.w x * z.val)))) = x

end ParticularLift

open ParticularLift

/-- The canonical endoscopic realization gives a chart on its own maximal
torus. In any aligned realization, recover the comparison on the actual
coordinate systems, including the reflection equations. -/
def ParticularLiftComparisonStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : MW.Frame L)
      (κ : A.T.DualPoint),
    ∃ (H : A.T.Realization κ) (c : ConormChart A.T A.T.coinv),
      c.e = Iso.refl _ ∧ c.w = MulEquiv.refl _ ∧
      c.Realizes H.quasiSplit.isConnectedReductive H.i (A.T.endoPairs κ)) ∧
  ∀ {F : Type} [Field F] [NumberField F] {X Y : Triplet F} {C B : Coordinates F}
    (A : Framed X C) (D : Framed Y B) (f : Change B C),
    Aligned A D f → Nonempty (Comparison f)

end Langlands.Stabilization.Descent
