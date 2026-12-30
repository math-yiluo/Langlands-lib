import Langlands.Endoscopy.CoTempered.MixedSourceLevis
import Langlands.Representation.Aubert.Twisted.Extension
import Langlands.Representation.Smooth.FiniteLengthGrothendieck

/-! # Extending the pair of ordinary induced Jacquet modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open Aubert.General Aubert.Twisted
universe u v w i g r o a

namespace MixedSourceLevis

/-- The representation whose distribution is the ordinary term. -/
def induced {L : LocalGroup.{g}} (P : Ordinary.{g,r} L) (π : L.Irr.{g,r}) :
    SmoothRep.{0,g,max g r} ℂ (connected L).X :=
  letI := P.na
  (normalizedInductionFunctor P.h P.closed).obj
    ((jacquetFunctor P.h P.closed).obj (restriction L π))

/-- If there is a second component, conjugation by an involution in that
component identifies the two representations. -/
def Oriented (L : LocalGroup.{g}) (U V : SmoothRep.{0,g,r} ℂ (connected L).X) : Prop :=
  (∀ x : L.X, x ∈ L.identity) ∨
  ∃ (δ : IndexTwo L.identity.toSubgroup) (e : U ≃ₗ[ℂ] V),
    ∀ (h : L.identity.toSubgroup) (u : U),
      e (U.representation h u) = V.representation (δ.conjugation h) (e u)

end MixedSourceLevis
open MixedSourceLevis

/-- Length and conjugation on the connected group suffice for realization
of the averaged character on the full group. -/
def MixedSourceOrientationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {x : Key K} (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0)),
    (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
      (induced (Z.ordinaryChart e q) π).HasFiniteLength) →
    (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
      Oriented (B.group x) (induced (Z.ordinaryChart e q) π)
        (induced (Z.ordinaryChart e (mate x.G q)) π)) →
    Realizable Z e

#check MixedSourceOrientationStatement
end Langlands.Endoscopy.CoTempered
