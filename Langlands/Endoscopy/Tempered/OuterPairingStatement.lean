import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.Whittaker.Algebraic

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- The representation chosen for one full packet occurrence. -/
abbrev packetRep (j : (B.packet x).Occ) :=
  ((B.group x).model ((B.packet x).label j)).representation

/-- A finite combination of matching tests on the specified component. The
endoscopic value is normalized to one. The full traces detect the action of the
pinned involution on Whittaker lines, with zero contribution in their absence. -/
def DetectsOuterGeneric (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I)
    (ε : (B.group x).X) (U : Subgroup (B.group x).X) (χ : U →* ℂˣ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → B.S.Test (B.P x).group)
    (h : Fin n → (D.E x s).Tests),
    (∀ k, B.S.Support (B.P x) s (f k) ∧ (D.E x s).Matches (f k) (h k)) ∧
    (∑ k, c k * (D.E x s).value (h k)) = 1 ∧
    ∀ j : (B.packet x).Occ,
      let t := ∑ k, c k * B.S.theta (B.P x).group ((B.packet x).label j) (f k)
      (Subsingleton (functionals U χ (packetRep B x j)) → t = 0) ∧
      ∀ ℓ : functionals U χ (packetRep B x j), ℓ.val.comp (packetRep B x j ε) = t • ℓ.val

end

/-- On the two generic extensions, the full component label cancels the
involution on the Whittaker line. The hypotheses concern the full packet,
the supported character identity and detection by matched outer tests. -/
def OuterPairingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I)
    (ε : (B.group x).X) (U : Subgroup (B.group x).X) (χ : U →* ℂˣ),
    B.C.kind (B.P x).group = .evenO → x.G.Tempered x.ψ → B.Paired x →
    (B.P x).sArthur = 0 → s ∉ (B.P x).family.plus →
    ε ∉ (B.group x).identity → ε ^ 2 = 1 →
    D.ECR2 x → DetectsOuterGeneric B x D s ε U χ →
    (∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ j,
      Nontrivial (functionals U χ (packetRep B x j)) ↔ j = a ∨ j = b) →
    ∀ (j : (B.packet x).Occ) (ℓ : functionals U χ (packetRep B x j)),
      ℓ.val.comp (B.sign x j s • packetRep B x j ε) = ℓ.val

end Langlands.Endoscopy.Tempered
