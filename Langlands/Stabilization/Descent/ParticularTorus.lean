import Langlands.Stabilization.Descent.ParticularComparison
import Langlands.Stabilization.Descent.ParticularAlignment
import Langlands.Stabilization.Descent.DescentDualDatum

/-! # Torus coordinates of the pinned matrix realization in a descent frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme GeometricCoefficients DescentGeometry DescentDualDatum
open TwistedElliptic TwistedElliptic.GeometricRoot PrenormParameters
open Elliptic Endoscopy.LocalDuality Ngo

attribute [local instance] affine finiteType Endoscopy.MW.geometricAffine

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X}
  {p : h.Pinning} {L : QuasiSplitChart F} {A : MW.Frame L}
  {I : TwistedInnerForm X.twist L} {M : Model A I} {Q : A.T.Geom} {b : Q.P.Base}

/-- Transport along the given torus isomorphism of the aligned frame.
The representation, matrix size and distinguished lift are kept fixed. -/
structure Torus (C : Comparison X p.d) (e : Alignment p M Q b) where
  N : A.T.MatrixTwist X.L.n
  lift : N.lift = X.dualTwist
  model : DualModel F L.group X.base.galoisL
  embed_eq : model.embed A.T.choice = N.j
  pull : ∀ z, N.j z = C.model.embed (choice X.group p.d C.maximal)
    (dualPullback (choice X.group p.d C.maximal) A.T.choice e.torus.hom z)
  range_eq : N.j.range = (C.R.rationalMatrix.comp (dualSection (pinningDatum p.d))).range
  pinned : PinnedLift C.M.D N
  roots : ∀ ν, IsDualRoot A.T.choice X.base.galoisL N.j ν ↔ ν ∈ Set.range Q.P.coroot
  coroot : ∀ j, (Q.orbitOf (e.index j)).dual ≫ geomTorusMap A.T.R.r =
    cocharacterLattice.congr e.torus (p.d.rootDatum.coroot j)
  twist : ∀ j, e.index ((Endoscopy.MW.pinnedTwist p.d X.twist).val.indexEquiv j) =
    Q.σ (e.index j)
  norm : ∀ (s : Point A.T) (z : TorusDualPoints A.T.choice),
    (∀ y : Adelic.X A.T.R.Tsc, s (ofAdd y) = z (ofAdd (y ≫ geomTorusMap A.T.R.r))) →
    ∀ j, s (ofAdd (Q.orbitOf (e.index j)).toRoot.corootSum) =
      z (ofAdd (Q.twist.Nc (e.index j)))
  represents : ∀ (D : X.Datum) x, D.IsEquivalence C.M.D x → Represents D N 1 1 x

/-- On a particular host the comparison can be read in every aligned
frame, including the coroot norm on the simply connected resolution. -/
def TorusStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X}
    {p : h.Pinning} {L : QuasiSplitChart F} {A : MW.Frame L}
    {I : TwistedInnerForm X.twist L} {M : Model A I} {Q : A.T.Geom} {b : Q.P.Base}
    (C : Comparison X p.d) (e : Alignment p M Q b), Nonempty (Torus C e)

end Langlands.Stabilization.Descent.ParticularDual
