import Langlands.Endoscopy.CoTempered.StarWeightSupport
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.JacquetScaling

/-! # The Weil support of the ordinary standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation Matrix
open scoped Classical
universe u g r i o w t v k a l
set_option maxHeartbeats 3500000

/-- Both the ordinary tempered blocks and the original segments have their
Weil names among those of the inducing co-tempered parameter. -/
def StarOrdinarySupportStatement : Prop :=
  StarWeightSupportStatement.{u} → StarTwistRigidityStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (L : TableLabels B W)
    (Z : InitialSegmentLabels c), B.Presents c.pres.residual → B.Presents c.mark.ordinary.key →
    (B.P c.mark.ordinary.key).bad = 0 →
    TemperedBlockLabels L c.blocks.basis c.mark.ordinary.key c.mark.ordinary.coord →
    (∀ h ∈ c.mark.hnt.m₀, BoundedOnWeil (c.mark.ordinary.weil h.ρ)) →
    JacquetGamma.Infinitesimal c.X.D.factors →
    (∀ j, (L.label c.mark.ordinary.key j).1 ∈ Set.range c.blocks.label) ∧
      ∀ h ∈ c.mark.hnt.m₀, Z.f h.ρ ∈ Set.range c.blocks.label

end Langlands.Endoscopy.CoTempered
