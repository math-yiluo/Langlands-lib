import Langlands.Endoscopy.Tempered.ResidualNormalizationStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a j t

/-- Recover the two generic full occurrences from the connected datum and
the detected value of the residual endoscopic distribution. -/
def OuterGenericFiberStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G : Index (Quadratic W)) (M : G.ProperLevi),
    (∀ y : Key K, y.G = M.residual → y.G.Smaller G → y.G.Tempered y.ψ → D.ECR2 y) →
    ∀ (x : Key K), x.G = M.residual → 0 < x.G.degree → x.G.Tempered x.ψ →
    B.C.kind (B.P x).group = .evenO → B.Paired x → (B.P x).sArthur = 0 →
    Function.Injective (B.packet x).pairing →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X),
    s ∉ (B.P x).family.plus → ε ∉ (B.group x).identity → ε ^ 2 = 1 →
    ∀ (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ)
      (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ) (h : N →* U),
    Function.Surjective h → (∀ n, ((h n : residualGroup B x) : (B.group x).X) = n) →
    (∀ n, χ (h n) = ψ n) → DetectsOuterGeneric B x D s ε N ψ →
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
      {J : Type j} {V : J → Type r} [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
      (tag : ∀ b, (S b).I → J) (label : J → ConnectedElements B x → ℂ),
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) →
    (∀ b k z, label (tag b k) z = B.sign x b z.val) →
    Generic.SmoothStrong U χ ρ label →
    x.G.Smaller G ∧
    (∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ d,
      Nontrivial (functionals N ψ (packetRep B x d)) ↔ d = a ∨ d = b) ∧
    ∀ (d : (B.packet x).Occ) (ℓ : functionals N ψ (packetRep B x d)),
      ℓ.val.comp (B.sign x d s • packetRep B x d ε) = ℓ.val

end Langlands.Endoscopy.Tempered
