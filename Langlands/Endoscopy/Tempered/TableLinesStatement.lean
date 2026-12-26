import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Generic.TableComparison
import Langlands.Endoscopy.Generic.ProductMultiplicity

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Generic

universe u v w i g r o j b h z e l

set_option maxHeartbeats 1600000 in
/-- The Whittaker bound for each irreducible in any full restriction,
including those outside the selected connected packet. -/
def TableLinesStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (H : TableChart B X w'),
    (∀ d, ∃ a, (X.full w').label a = (B.packet x).label d) →
    UnitMultiplicity w'.U w'.χ X.Q.π →
    (B.C.kind (B.P x).group = .evenO → ∃ t : X.G, ∀ u : w'.U,
      ∃ v : w'.U, t * H.c u.val = v.val * t ∧ w'.χ v = w'.χ u) →
    ∀ (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (p : w'.U ≃* N),
    (∀ u, (p u).val = (H.β u.val).val) → (∀ u, ψ (p u) = w'.χ u) →
    ∀ (hn : N ≤ residualGroup B x) (d : (B.packet x).Occ)
      (V : Type l) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (residualGroup B x) V),
    ρ.IsIrreducible → ∀ f : ρ.IntertwiningMap (residualRep B x d), Function.Injective f →
      Outer.AtMostOne (N.subgroupOf (residualGroup B x))
        (ψ.comp (Subgroup.subgroupOfEquivOfLe hn).toMonoidHom) ρ

end Langlands.Endoscopy.Tempered
