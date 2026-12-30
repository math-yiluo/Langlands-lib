import Langlands.Endoscopy.TwistedTransferFactor.CentralNorm
import Langlands.Endoscopy.TwistedTransferFactor.CentralLift

/-! # The auxiliary exact sequence in a common norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {C : AlgebraicFundamentalGroup.Choice F G}
  {α : G ≅ G} {θ : H ≅ H} {z : ZExtension H} {L : StableTorus C α}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "cb" => CommGroupScheme.baseChange (toAlgebraicClosure F)

/-- A geometric identification of the source torus with the pinned one carries
both the inclusion and the endoscopic norm to the chart maps up to conjugacy. -/
def AuxiliaryTorus.InChart (P : AuxiliaryTorus z L) (N : NormData α θ) : Prop :=
  ∃ (e : (cb).obj L.T ≅ N.chart.P.torus) (x : rationalPoints ((bc).obj G))
    (y : rationalPoints ((bc).obj H)),
    (bc).map L.i ≫ (((bc).obj G).innerIso x).hom =
      CommGroupScheme.groupHom e.hom ≫ N.chart.P.inclusion ∧
    (bc).map (CommGroupScheme.groupHom P.N ≫ P.i) ≫ (((bc).obj H).innerIso y).hom =
      CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom N.chart.ξ ≫ N.chart.Q.inclusion

/-- A common chart with integral pullback of roots gives the short exact sequence
of geometric points with Galois action used in the auxiliary construction. -/
def AuxiliaryChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {C : AlgebraicFundamentalGroup.Choice F G}
    {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ) {z : ZExtension H} {L R : StableTorus C α}
    (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R),
    PullsRootLattice N.chart → P.InChart N → Q.InChart N →
    P.CompatibleCenters Q ∧ Function.Surjective (P.forget Q) ∧
    (∀ σ x, P.forget Q ((P.pair Q).action σ x) = (L.torusPair R).action σ (P.forget Q x)) ∧
    ∃! j, P.Inserts Q j ∧ Function.Injective j ∧
      (∀ σ : GaloisSide F, ∀ c, j (σ • c) = (P.pair Q).action σ (j c)) ∧
      j.range = (P.forget Q).ker

end Langlands.Endoscopy.TwistedTransferFactor
