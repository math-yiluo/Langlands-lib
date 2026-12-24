import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransfer

/-! # Steps of the rational transfer of strongly regular elliptic classes

The existence half of Kottwitz (1986), §6.10(b), split into five statements and the
reduction of `RationalTransferExistenceStatement` to them. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The image in the ambient group of a rational point of an endoscopic torus under an
admissible isomorphism over the algebraic closure has a Galois-stable geometric class. -/
def AdmissibleImageGaloisStableStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
    (x : ComplexGL L.n), AdmissibleVia M A b a f x →
    IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G
      (rationalPoints.map
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) b.torus.toGrp t))))

/-- An admissible isomorphism over the algebraic closure from an endoscopic torus to a
rational maximal torus, taking a rational point to a rational point with that torus as
centralizer, is the base change of an isomorphism over `F`. -/
def AdmissibleDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp),
    (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy a.inclusion →
    ∀ (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)
      (x : ComplexGL L.n), AdmissibleVia M A b a f x →
      rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) b.torus.toGrp t) =
        baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) a.torus.toGrp t' →
      ∃ f₀ : b.torus ≅ a.torus,
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f₀ = f ∧
        rationalPoints.map (CommGroupScheme.groupHom f₀.hom) t = t'

/-- A rational maximal torus of the ambient group admitting a rational admissible
isomorphism from an elliptic maximal torus of the endoscopic group is elliptic. -/
def AdmissibleEllipticStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (A : GaloisEllipticTriple F L) (b : Choice F A.H) (a : Choice F G) (f : b.torus ≅ a.torus)
      (x : ComplexGL L.n),
      AdmissibleVia M A b a
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f) x →
      IsEllipticTorus b → IsEllipticTorus a

/-- The five steps of rational transfer give `RationalTransferExistenceStatement`. -/
def RationalTransferExistenceReductionStatement : Prop :=
  AdmissibleImageGaloisStableStatement → StronglyRegularStableClassRationalStatement →
    RationalCentralizerTorusStatement → AdmissibleDescentStatement →
    AdmissibleEllipticStatement → RationalTransferExistenceStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
