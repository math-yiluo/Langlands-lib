import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.Endoscopy.Tempered.OuterPairingStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Whittaker

universe u v w i g r o a

/-- Residual generic information at the chosen representative. The character
on the connected component group suffices only in the identity case. -/
def SignedResidualGeneric {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : Packet.A (B.P x).I) (ε : (B.group x).X)
    (N : Subgroup (B.group x).X) (ψ : N →* ℂˣ) : Prop :=
  (ε = 1 ∧ s ∈ (B.P x).family.plus ∧
    ∀ k, Nontrivial (functionals N ψ (packetRep B x k)) →
      ∀ z ∈ (B.P x).family.plus, B.sign x k z = 1) ∨
  (B.C.kind (B.P x).group = .evenO ∧ B.Paired x ∧ s ∉ (B.P x).family.plus ∧
    ε ∉ (B.group x).identity ∧ ε ^ 2 = 1 ∧ DetectsOuterGeneric B x D s ε N ψ ∧
    ∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ k,
      Nontrivial (functionals N ψ (packetRep B x k)) ↔ k = a ∨ k = b)

set_option maxHeartbeats 1600000 in
/-- The paired extension with the residual shift fixes all inducing
Whittaker functionals in a proper signed presentation. -/
def SignedLeviWhittakerStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (U : R.linear.Twists p) (F : R.LeviFactors p),
    0 < p.t → p.residual.G.Tempered p.residual.ψ → (B.P p.residual).sArthur = 0 →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR2 y) →
    R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
    ∀ (z : p.Word) (ε : (B.group p.residual).X),
    F.ProductIdentity U z.toWeyl z.s₀ →
    ∀ (N : ∀ b, Subgroup (R.linear.points b)) (ψ : ∀ b, N b →* ℂˣ)
      (H : Subgroup (B.group p.residual).X) (ξ : H →* ℂˣ),
    SignedResidualGeneric B p.residual D z.s₀ ε H ξ →
    let L := fun b => functionals (N b) (ψ b) (R.linear.factor b).representation
    (∀ j, B.C.dim (p.gl j) < x.G.degree → Module.finrank ℂ (L (p.gl j)) = 1) →
    (∀ j, B.C.dim (p.gl j) < x.G.degree → ∀ ℓ : L (p.gl j),
      ℓ.val.comp (U.T (p.gl j)).toLinearMap = ℓ.val) →
    ∀ (A : Subgroup (R.linear.Levi p)) (χ : A →* ℂˣ),
    (∀ j (n : N (p.gl j)), ∃ a : A, a.val = (Pi.mulSingle j n.val, 1) ∧ χ a = ψ _ n) →
    (∀ h : H, ∃ a : A, a.val = (1, h.val) ∧ χ a = ξ h) →
    ∀ k : (B.packet p.residual).Occ,
    let c := (B.packet p.residual).toSupport k
    (∀ j, (B.packet p.residual).toSupport j = c →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) →
    p.residual.G.Smaller x.G ∧ (∀ j, B.C.dim (p.gl j) < x.G.degree) ∧
    R.ScalarAt p U z.toWeyl ((B.P p.residual).family.centralRelations.mkQ z.s₀)
      c (B.sign p.residual k z.s₀) ∧
    ∀ Ω : functionals A χ (R.linear.inducing p c),
      Ω.val.comp (R.shifted p z.toWeyl z.s₀ ε c) = Ω.val

end Langlands.Endoscopy.Tempered
