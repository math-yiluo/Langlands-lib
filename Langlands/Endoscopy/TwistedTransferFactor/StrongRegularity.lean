import Langlands.Endoscopy.TwistedTransferFactor.Norm

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u

/-- A torus point with trivial Weyl stabilizer has full centralizer the torus.
Consequently strong G-regularity implies strong regularity in the target of
the norm chart, as in KS Lemma 3.3.C(2). -/
def StrongRegularityStatement : Prop :=
  (∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (H : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive H →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ H),
      IsSplitTorus T.toGrp → IsMaximalTorus i → ∀ t : rationalPoints T.toGrp,
      (∀ y ∈ Subgroup.normalizer ((rationalPoints.map i).range : Set (rationalPoints H)),
        Commute y (rationalPoints.map i t) → y ∈ (rationalPoints.map i).range) →
      ∀ y : rationalPoints H, Commute y (rationalPoints.map i t) ↔
        y ∈ (rationalPoints.map i).range) ∧
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H) (N : NormChart θ β), N.WeylCompatibility →
    ∀ γH, StronglyGRegular N γH → GeometricallyStrong β γH

end Langlands.Endoscopy.TwistedTransferFactor
