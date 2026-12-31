import Langlands.Endoscopy.TwistedTransferFactor.DiagramTransport
import Langlands.Endoscopy.TwistedTransferFactor.GeometricCoroot
import Langlands.Endoscopy.TwistedTransferFactor.WeylComparison
import Langlands.Endoscopy.TwistedTransferFactor.DualIntertwining

/-! # The centre chart from a pinned dual torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer
open CentreLattice CentralPairing TransferFactor Parameter Generic Data
universe u v
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Generation of the ambient dual group by the torus and root homomorphisms
for the coroots of the pinning, expressed by testing subgroups. -/
def DualChart.RootGenerated {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {N : NormChart α β}
    {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (C : DualChart N D) : Prop :=
  ∀ B : Subgroup (ComplexGL L.n), C.jG.range ≤ B →
    (∀ i f, IsDualRootHom L.group C.jG (N.P.rootDatum.coroot i) f → f.range ≤ B) → L.dual ≤ B

/-- Under root generation and closed embedding of the matrix torus, the dual of
the geometric projection realizes the whole centre with its Weil action. -/
def PinnedCentreStatement : Prop :=
  ∀ {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] (q : W →* (K ≃ₐ[F] K))
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom],
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    ∀ {α : B.obj G ≅ B.obj G} {β : H ≅ H} {N : NormChart α β}
      {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
      (C : DualChart N D), C.RootGenerated → IsClosedEmbedding C.jG →
      ∀ (R : C.WeylActions q) {x : rationalPoints (B.obj G)},
        DiagramTransport N.P x R.ambient →
        ∃! Z : CentreChart q hG L, ∀ π, IsGeometricProjection hG N.P.inclusion π →
          Z.j = C.jG.comp (pull π)

end Langlands.Endoscopy.TwistedTransferFactor
