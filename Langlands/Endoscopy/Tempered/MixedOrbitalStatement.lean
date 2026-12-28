import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.CoTempered.LeviIndex

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered
open scoped Classical TensorProduct
universe u v w i g r o a d

namespace MixedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} {p : B.ProperInduction x}
    {L : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w) (ε : (B.group p.residual).X)

/-- Remove the residual multiplier of the representative. -/
def original (c : p.Class) :=
  (p.inducing L c (1, ε⁻¹)).comp (T c).extension.toLinearMap

set_option maxHeartbeats 1400000 in
/-- Full trace before moving the residual multiplier to the representative,
with the index of the identity subgroup on points. -/
def pointTrace [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X] (φ : SchwartzBruhat (p.Levi L)) : ℂ :=
  (↑(B.pointIndex (B.P p.residual).group) : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution ((blocks p L).haar.prod (B.group p.residual).haar)
        (p.inducing L c) (p.inducing_admissible L c)
        (original (p := p) (L := L) (w := w) T ε c) φ

end MixedLevi

set_option maxHeartbeats 4800000 in
/-- Ordered matching at the point group indices supplies the shifted
normalization and determinant transport, including the split endpoint. -/
def MixedOrbitalStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P : ParabolicModel (B.group x).X (p.Levi L)) (w : P.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) →
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      (y.G ≠ Index.splitEven 0 → ResidualComponent B y s ε) →
      (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
      ∀ (Y : D.OrderedCuts y s), OrderedResidual.Geometry Y →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      ∀ (H : LocalGroup.{g}) (stable : Distribution H.X) {Γ : Type d}
        (O : Γ → Distribution (p.GLProduct L)) (E : Γ → Distribution H.X)
        (F : Set (SchwartzBruhat (p.GLProduct L))), Submodule.span ℂ F = ⊤ →
      (∀ f ∈ F, ∃ g, Φ f = stable g ∧ ∀ γ, O γ f = E γ g) →
      (∀ φ k, LeviIndex.Supported D y s H k →
        (∀ γ δ, LeviIndex.ratio D y s * O γ (Distribution.partialApplySnd (OrderedResidual.source Y δ) φ) =
          E γ (Distribution.partialApplySnd (OrderedResidual.target Y δ) k)) →
        MixedLevi.pointTrace T ε φ = LeviIndex.pointTarget D y s H stable k) →
      Generic.ProductECR B Q (D.E y s) ∧ MixedLevi.Compatible T s ε ∧ ResidualNatural B y s ε ∧
      (∃ f ∈ F, Φ f ≠ 0 ∧ ∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation Q (D.E y s) n) ∧
          MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j)) ∧
      (∀ f h, MixedLevi.trace T ε f h = Φ f * B.S.distribution (B.P y) Q s h) ∧
      (∀ j, let c := Q.toSupport j
        (T c).extension.toLinearMap = B.sign y j s • TensorProduct.map U.toLinearMap
          (((B.group y).model c.val).representation ε) ∧
        original T ε c = B.sign y j s • TensorProduct.map U.toLinearMap LinearMap.id) ∧
      (y.G = Index.splitEven 0 → ∀ N ξ, SignedResidualGeneric B y D s ε N ξ)

end Langlands.Endoscopy.Tempered

#check Langlands.Endoscopy.Tempered.MixedOrbitalStatement
