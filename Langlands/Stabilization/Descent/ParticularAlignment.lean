import Langlands.Stabilization.Descent.ParticularPinning
import Langlands.Stabilization.Descent.ParameterCoordinates
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGalois

/-! # Transport of the particular pinning and its marked origin to the frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients TwistedElliptic GeometricRoot PrenormParameters

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X}
  {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm X.twist L}

attribute [local instance] Host.groupAffine Host.groupFiniteType Host.geometricAffine

/-- A single geometric conjugation identifies the tori and the based absolute
root data, and puts the rational marked point in the framed centre. -/
structure Alignment (p : h.Pinning) (M : Model A D) (Q : A.T.Geom) (b : Q.P.Base) where
  x : Geom L.group
  torus : p.d.toSplitPinning.torus ≅ geometric A.T.R.T
  square : p.d.toSplitPinning.inclusion ≫ D.groupIso.hom ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm x)).hom =
    CommGroupScheme.groupHom torus.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map A.T.R.t
  index : p.d.rootIndex ≃ Q.J
  root : ∀ a, characterLattice.congr torus (p.d.rootDatum.root a) = Q.P.root (index a)
  coroot : ∀ a, cocharacterLattice.congr torus (p.d.rootDatum.coroot a) = Q.P.coroot (index a)
  simple : ∀ a, a ∈ p.d.base.support ↔ index a ∈ b.support
  pairing : ∀ a c, Q.P.pairing (index a) (index c) = p.d.rootDatum.pairing a c
  twist : ∀ a, index (p.pinned.indexEquiv a) = Q.σ (index a)
  galois : ∀ σ a, Q.orbitOf (index ((p.d.galoisAction σ).indexEquiv a)) =
    Q.galOrbit σ (Q.orbitOf (index a))
  centres : Subgroup.center (Geom X.group.G) ≃* centre A
  centres_apply : ∀ z, A.T.incl (centres z).val = geomIso D.groupIso z.val
  centres_twist : ∀ z w : Subgroup.center (Geom X.group.G), geomAut X.twist z.val = w.val →
    A.T.twist (centres z).val = (centres w).val
  origin : centre A
  translate : D.translate x (geometricPoint h.a) = A.T.incl origin.val
  translate_centre : ∀ z : Subgroup.center (Geom X.group.G), D.translate x (z.val * geometricPoint h.a) =
    A.T.incl ((centres z).val * origin.val)
  present_centre : ∀ z, M.present 1 (QuotientGroup.mk (centres z * origin)) =
    A.T.conorm ((centres z).val * origin.val)
  origin_fixed : ∀ σ, M.origin σ (QuotientGroup.mk origin) = QuotientGroup.mk origin

/-- Transport the supplied particular pinning to the specified stable base
in the same coordinates, keeping the change of origin. -/
def ParticularAlignmentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X}
    (p : h.Pinning) {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm X.twist L}
    (M : Model A D) (Q : A.T.Geom) (b : Q.P.Base),
    (∀ j, Q.σ j ∈ b.support ↔ j ∈ b.support) →
    (∀ σ a, Q.galOrbit σ a ∈ Q.orbitOf '' b.support ↔ a ∈ Q.orbitOf '' b.support) →
    Nonempty (Alignment p M Q b)

end Langlands.Stabilization.Descent.DescentGeometry
