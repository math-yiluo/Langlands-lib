import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.Tempered.ResidualNormalizationStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o j t

/-- Restrict a common representative for the residual action to any specified
list of connected models. The tags identify the summands without specifying
the operators on them. A choice of one occurrence per tag determines the
separate pairing and extension. -/
def ResidualDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    B.Paired x →
    (∀ a b, (B.packet x).label a = (B.packet x).label b →
      (B.packet x).pairing a = (B.packet x).pairing b) →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X) (θ : residualGroup B x ≃* residualGroup B x),
    ResidualComponent B x s ε →
    (∀ h : residualGroup B x, (θ h : (B.group x).X) = ε * h * ε⁻¹) →
    (∀ b, IsAdmissible (residualRep B x b)) →
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
      {J : Type j} [DecidableEq J] {V : J → Type r}
      [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
      (tag : ∀ b, (S b).I → J) (pick : J → Σ b, (S b).I),
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) →
    (∀ d, tag (pick d).1 (pick d).2 = d) →
    ∃ (p : J → ℂˣ) (T : ∀ d, Extension θ (ρ d))
      (R : ResidualRestriction.{u,v,w,i,g,r,o,j,t} B x s ε ρ p T),
      (∀ b, ∃ e : R.I b ≃ (S b).I, ∀ k, R.tag b k = some (tag b (e k))) ∧
      (∀ b k y, R.proj b k (R.inc b k y) = y) ∧
      (∀ d, residualWeight B x R d =
        (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
          ∑ b, ∑ k : (S b).I, if tag b k = d then (1 : ℂ) else 0) ∧
      ∀ d, (p d : ℂ) = B.sign x (pick d).1 s ∧
        (T d).toLinearMap ^ 2 = 1 ∧ (ε = 1 → (T d).toLinearMap = 1) ∧
        ∀ b (f : (ρ d).IntertwiningMap (residualRep B x b)),
          f.toLinearMap ∘ₗ ((p d : ℂ) • (T d).toLinearMap) =
            (B.sign x b s • packetRep B x b ε) ∘ₗ f.toLinearMap

end Langlands.Endoscopy.Tempered
