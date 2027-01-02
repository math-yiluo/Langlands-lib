import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm

/-! # Norm charts for inner twists -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- For an inner source twist the adjusted origin lies in the pinned torus,
the pinned action is trivial, and the chart quotient is an isomorphism. -/
def IdentityChartStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ) (z : rationalPoints G),
    α.hom = (G.innerIso z).hom →
    N.e * z ∈ N.sourceT.range ∧ N.a.groupIso = Iso.refl G ∧
    CommGroupScheme.groupHom N.a.torusIso.hom = 𝟙 _ ∧ N.twistDet = 1 ∧
    IsIso (CommGroupScheme.groupHom N.ξ)

end Langlands.Endoscopy.TwistedTransferFactor
