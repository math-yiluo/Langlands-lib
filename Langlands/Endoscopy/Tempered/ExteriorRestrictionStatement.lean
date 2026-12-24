import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o

/-- With an exterior component, restriction is irreducible and the fibre
of each restriction is a pair with opposite signs. Connected multiplicity
one then bounds the Whittaker space of each full occurrence. -/
def ExteriorRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    B.Paired x → (B.packet x).MultiplicityFree →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε → ε ≠ 1 →
    (∀ b : (B.packet x).Occ, IsAdmissible (residualRep B x b) ∧
      Representation.IsIrreducible (residualRep B x b) ∧
      ∃ c : (B.packet x).Occ, c ≠ b ∧ B.sign x c s = -B.sign x b s ∧
        ∀ a : (B.packet x).Occ, Nonempty (Representation.Equiv (residualRep B x b) (residualRep B x a)) ↔
          a = b ∨ a = c) ∧
    ∀ (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (h : N ≤ residualGroup B x),
      (∀ (V : Type r) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (residualGroup B x) V),
        IsAdmissible ρ → ρ.IsIrreducible →
        Outer.AtMostOne (N.subgroupOf (residualGroup B x))
          (ψ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) ρ) →
      ∀ b : (B.packet x).Occ, Outer.AtMostOne N ψ (packetRep B x b)

end Langlands.Endoscopy.Tempered
