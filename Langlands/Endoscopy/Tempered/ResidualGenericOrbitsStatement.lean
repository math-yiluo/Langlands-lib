import Langlands.Endoscopy.Tempered.ResidualDescentStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o j t p

/-- Genericity and connected labels on all summands given the strong generic
member property on a selection meeting each restricted full representation. -/
def ResidualGenericOrbitsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    B.Paired x → (B.packet x).MultiplicityFree →
    ∀ (s : A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε →
    ∀ (U : Subgroup (residualGroup B x)) (χ : U →* ℂˣ),
    (∀ y : (B.group x).X, ∃ (e : (B.group x).X) (h : residualGroup B x),
      y = e * h ∧ ∀ u : U, ∃ u' : U, χ u' = χ u ∧
        e * (u.val : (B.group x).X) = (u'.val : (B.group x).X) * e) →
    ∀ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
      {J : Type j} {V : J → Type r} [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
      (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
      (tag : ∀ b, (S b).I → J) (label : J → ConnectedElements B x → ℂ),
    (∀ d, ∃ b k, tag b k = d) →
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) →
    (∀ b k z, label (tag b k) z = B.sign x b z.val) →
    ∀ {P : Type p} (pick : P → J), (∀ b, ∃ k a, tag b k = pick a) →
    Generic.SmoothStrong U χ (fun a => ρ (pick a)) (fun a => label (pick a)) →
    (∀ b k k', Nontrivial (functionals U χ (ρ (tag b k))) ↔
      Nontrivial (functionals U χ (ρ (tag b k')))) ∧
    (∀ d, Nontrivial (functionals U χ (ρ d)) → ∀ z, label d z = 1) ∧
    (ε = 1 → B.C.kind (B.P x).group = .evenO → s ∈ (B.P x).family.plus) ∧
    (ε ≠ 1 → (∀ b, Subsingleton (S b).I) ∧ Generic.SmoothStrong U χ ρ label)

end Langlands.Endoscopy.Tempered
