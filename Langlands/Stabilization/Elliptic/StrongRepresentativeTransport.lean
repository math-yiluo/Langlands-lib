import Langlands.Stabilization.Elliptic.RegularTransfer

/-! # Transport of strongly regular elliptic representatives -/

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- An isomorphism taking a chosen torus onto another chosen torus transports
ellipticity, the represented point centralizer, and the section itself. -/
def StrongRepresentativeTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    (r : StrongRepresentative F H) (b : Choice F G) (e : H ≅ G) (f : r.a.torus ≅ b.torus),
    r.a.inclusion ≫ e.hom = CommGroupScheme.groupHom f.hom ≫ b.inclusion →
    let t := rationalPoints.map (CommGroupScheme.groupHom f.hom) r.t
    IsEllipticTorus b ∧
    (G.pointCentralizer (rationalPoints.map b.inclusion t)).IsRepresentedBy b.inclusion ∧
    rationalPoints.map b.inclusion t = rationalPoints.map e.hom r.element

end Langlands.Stabilization.Elliptic
