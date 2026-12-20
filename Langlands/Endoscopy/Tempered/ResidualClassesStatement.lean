import Langlands.Endoscopy.Tempered.ResidualDescentStatement
import Langlands.Endoscopy.Tempered.RegularCoefficientStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o t

/-- Connected residual classes from all the summands of the full packet.
The tag identifies equivalent summands, retaining the original indices for
the occurrence sum. The connected signs descend and every class is fixed
by the action belonging to the given component. -/
def ResidualClassesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    0 < x.G.degree → B.Paired x → (B.packet x).MultiplicityFree →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε →
    (∀ b, IsAdmissible (residualRep B x b)) ∧
    Nonempty (∀ b, Splitting.{g,r,r,0} (residualRep B x b)) ∧
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b)),
    ∃ (n : ℕ) (L : CharacterFamily.{g,0,r} (residualGroup B x) (Fin n))
      (tag : ∀ b, (S b).I → Fin n) (label : Fin n → ConnectedElements B x → ℂ),
      (Pairwise fun a d => ¬ Nonempty ((L.rep a).Equiv (L.rep d))) ∧
      (∀ d, ∃ b k, tag b k = d) ∧
      (∀ b k, Nonempty (((S b).rep k).Equiv (L.rep (tag b k)))) ∧
      (∀ b k z, label (tag b k) z = B.sign x b z.val) ∧
      ∀ (θ : residualGroup B x ≃* residualGroup B x),
        (∀ h : residualGroup B x, (θ h : (B.group x).X) = ε * h * ε⁻¹) →
        ∀ d, Nonempty (Extension θ (L.rep d))

end Langlands.Endoscopy.Tempered
