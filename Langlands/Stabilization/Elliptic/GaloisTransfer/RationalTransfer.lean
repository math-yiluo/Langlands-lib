import Langlands.Stabilization.Elliptic.RationalTransfer
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer

/-! # Rational transfer and descent of strongly regular representatives -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A representative of an endoscopic class with strongly regular image has a
rational image: a rational representative of the quasi-split group and an
admissible isomorphism over `F` of the two centralizers taking one section to
the other. -/
def RationalTransferExistenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (A : GaloisEllipticTriple F L) (r : StrongRepresentative F A.H), HasStrongImage M A r →
    ∃ (r' : StrongRepresentative F G) (f : r.a.torus ≅ r'.a.torus) (x : ComplexGL L.n),
      rationalPoints.map (CommGroupScheme.groupHom f.hom) r.t = r'.t ∧
      AdmissibleVia M A r.a r'.a
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f) x

/-- Rational transfer and `StrongRepresentativeDescentStatement` give `RegularTransferStatement`. -/
def RegularTransferReductionStatement : Prop :=
  RationalTransferExistenceStatement → StrongRepresentativeDescentStatement →
    RegularTransferStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
