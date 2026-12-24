import Langlands.Endoscopy.TwistedTransferFactor.StrongRegularity
import Langlands.Stabilization.Elliptic.RegularTransfer

/-! # Strong regularity under comparison of dual tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Transfer the full centralizer condition to a geometric torus point in the
second group using compatible embeddings of the dual tori and the Weyl criterion. -/
def PairRegularityStatement : Prop :=
  Endoscopy.TwistedTransferFactor.StrongRegularityStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {L R : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (N : DualModel F H R),
    IsConnectedReductive H → ∀ (r : StrongRepresentative F G) (b : Choice F H),
    let β := algebraBaseMap F (AlgebraicClosure F)
    let T := CommGroupScheme.baseChange β
    let B := GroupScheme.baseChange β
    ∀ (f : T.obj b.torus ≅ T.obj r.a.torus) (j : ComplexGL R.n →* ComplexGL L.n),
      (∀ x ∈ R.dual, j x ∈ L.dual) →
      (∀ z, j (N.embed b (dualPullback b r.a f.hom z)) = M.embed r.a z) →
      ∀ t : rationalPoints (T.obj b.torus).toGrp,
        rationalPoints.map (CommGroupScheme.groupHom f.hom) t =
          baseChangeSectionHom β r.a.torus.toGrp r.t →
        ((B.obj H).pointCentralizer (rationalPoints.map (B.map b.inclusion) t)).IsRepresentedBy
          (B.map b.inclusion)

end Langlands.Stabilization.Elliptic
