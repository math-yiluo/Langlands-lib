import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.Tempered.SignedLeviWhittakerStatement
import Langlands.Endoscopy.Tempered.ResidualGenericOrbitsStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a j t q

/-- The connected packet is given on a selection meeting every full
restriction. Connected labels are read on each constituent. -/
def ResidualSelection {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) (hN : N ≤ residualGroup B x) : Prop :=
  let U := N.subgroupOf (residualGroup B x)
  let χ := ψ.comp (Subgroup.subgroupOfEquivOfLe hN).toMonoidHom
  (∀ y : (B.group x).X, ∃ (e : (B.group x).X) (h : residualGroup B x),
    y = e * h ∧ Outer.Preserves e N ψ) ∧
  ∃ (S : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
    (J : Type j) (V : J → Type r) (_ : ∀ d, AddCommGroup (V d)) (_ : ∀ d, Module ℂ (V d))
    (ρ : ∀ d, Representation ℂ (residualGroup B x) (V d))
    (tag : ∀ b, (S b).I → J) (label : J → ConnectedElements B x → ℂ),
    (∀ d, ∃ b k, tag b k = d) ∧
    (∀ b k, Nonempty (((S b).rep k).Equiv (ρ (tag b k)))) ∧
    (∀ b k z, label (tag b k) z = B.sign x b z.val) ∧
    ∃ (P : Type q) (pick : P → J), (∀ b, ∃ k a, tag b k = pick a) ∧
      Generic.SmoothStrong U χ (fun a => ρ (pick a)) (fun a => label (pick a))

set_option maxHeartbeats 1400000 in
/-- Residual packet data for an arbitrary proper induction of a tempered
parameter. No determinant condition is imposed on a connected group. -/
def SignedResidualPacketStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (p : B.ProperInduction x),
    B.Presents x → x.G.Tempered x.ψ →
    let y := p.residual
    B.Paired y → (B.packet y).MultiplicityFree →
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
    ∀ (s : A (B.P y).I) (ε : (B.group y).X), ResidualComponent B y s ε →
    ∀ (N : Subgroup (B.group y).X) (ψ : N →* ℂˣ) (hN : N ≤ residualGroup B y),
    ResidualSelection.{u,v,w,i,g,r,o,j,t,q} B y N ψ hN →
    (ε ≠ 1 → 0 < y.G.degree ∧ Function.Injective (B.packet y).pairing ∧
      DetectsOuterGeneric B y D s ε N ψ) →
    y.G.Smaller x.G ∧ y.G.Tempered y.ψ ∧ (B.P y).sArthur = 0 ∧
    (∀ k, B.C.dim (p.gl k) < x.G.degree ∧ B.C.arthurDim (p.gl k) = 1) ∧
    (∀ k, Nontrivial (functionals N ψ (packetRep B y k)) →
      ∀ z : ConnectedElements B y, B.sign y k z.val = 1) ∧
    ((B.C.kind (B.P y).group = .evenO ∨ s ∈ (B.P y).family.plus) →
      SignedResidualGeneric B y D s ε N ψ) ∧
    ∀ k (ℓ : functionals N ψ (packetRep B y k)),
      ℓ.val.comp (B.sign y k s • packetRep B y k ε) = ℓ.val

end Langlands.Endoscopy.Tempered
