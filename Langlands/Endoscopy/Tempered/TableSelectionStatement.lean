import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Generic.TableComparison

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Generic

universe u v w i g r o j b h z e

set_option maxHeartbeats 1600000 in
/-- Realize a connected classical packet as a selection among all the
restricted full occurrences. The outer chart need only preserve the
Whittaker datum up to conjugation by the connected group. -/
def TableSelectionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (H : TableChart B X w'),
    (∀ c, B.C.dim (B.C.dualConj c) = B.C.dim c) →
    ∀ (occ : (B.packet x).Occ ≃ (X.full w').Occ),
    (∀ d, (X.full w').label (occ d) = (B.packet x).label d) →
    (∀ d y, (X.full w').pairing (occ d) ((X.labels w').q y) =
      (B.packet x).pairing d ((X.labels w').q y)) →
    X.GenericAt w' →
    (B.C.kind (B.P x).group = .evenO → ∃ t : X.G, ∀ u : w'.U,
      ∃ v : w'.U, t * H.c u.val = v.val * t ∧ w'.χ v = w'.χ u) →
    ∀ (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (p : w'.U ≃* N),
    (∀ u, (p u).val = (H.β u.val).val) → (∀ u, ψ (p u) = w'.χ u) →
    ∃ hN : N ≤ residualGroup B x, ResidualSelection.{u,v,w,i,g,r,o,o,0,j} B x N ψ hN

end Langlands.Endoscopy.Tempered
