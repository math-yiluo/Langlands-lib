import Langlands.Endoscopy.TwistedTransferFactor.Norm

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u

/-- On a pinned torus, commutativity cuts the twisted centralizer down to the
full fixed subgroup. The Weyl stabilizer at the corresponding norm is trivial. -/
def StabilizerStatement : Prop :=
  (∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G) (a : P.Iso P),
    a.groupIso = adjointAt θ e → ∀ t : rationalPoints P.torus.toGrp,
      IsMulCommutative ((rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e)) ↔
      ∀ x, x ∈ (rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e) ↔
        ∃ s, rationalPoints.map P.inclusion s = x ∧
          rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s = s) ∧
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H) (N : NormChart θ β), N.WeylCompatibility →
    ∀ t, IsMulCommutative ((rationalTwist θ).centralizer (N.sourceT t * N.e)) →
      ∀ y ∈ Subgroup.normalizer (N.targetT.range : Set (rationalPoints H)),
        Commute y (N.targetT (N.ξPoints t)) → y ∈ N.targetT.range

end Langlands.Endoscopy.TwistedTransferFactor
