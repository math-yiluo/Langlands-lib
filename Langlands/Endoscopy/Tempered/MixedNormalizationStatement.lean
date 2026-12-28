import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.CoTempered.LeviProduct

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical TensorProduct
open MixedLevi
open Langlands.Endoscopy.CoTempered.LeviProduct (Points)
universe u v w i g r o a

set_option maxHeartbeats 3200000 in
/-- Recover determinant transport for the full mixed Levi from joint matching.
The second option on an even residual group uses powers on the inducing spaces. -/
def MixedNormalizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      ResidualComponent B y s ε →
      (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      ∀ (H : LocalGroup.{g}) (stable : SchwartzBruhat H.X →ₗ[ℂ] ℂ)
        (joint : SchwartzBruhat (p.Levi L) → (Points D y s H → ℂ) → Prop),
      let src := fun f h => SchwartzBruhat.tensor (f : SchwartzBruhat (p.GLProduct L))
        (Hecke.TestFunction.leftTranslate ε⁻¹ h)
      let dst := fun (g : SchwartzBruhat H.X) (n : ℕ) (k : Fin n → (D.E y s).Tests)
        (z : Points D y s H) => g z.1 * ∑ j, B.S.tensor (k j).1 (k j).2 z.2
      (∀ f h g n k, joint (src f h) (dst g n k) →
        MixedLevi.trace T ε f h = stable g * ∑ j, (D.E y s).value (k j)) →
      ∀ (f : SchwartzBruhat (p.GLProduct L)) (g : SchwartzBruhat H.X),
      Φ f = stable g → stable g ≠ 0 →
      (∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
          joint (src f h) (dst g n k)) →
      (B.C.kind (B.P y).group = .evenO →
        (∀ h : B.S.Test (B.P y).group, B.S.OnComponent ((B.P y).family.det s + 1) h →
          joint (src f h) 0) ∨
        ((∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) ∧
          (∃ ℓ : Module.Dual ℂ (space p L), ℓ ≠ 0 ∧ ℓ.comp U.toLinearMap = ℓ) ∧
          ∀ c, ∃ n : ℕ, 0 < n ∧ (T c).extension.toLinearMap ^ n = 1)) →
      MixedLevi.Compatible T s ε ∧
      (∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
          MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j)) ∧
      (∀ f' h, MixedLevi.trace T ε f' h = Φ f' * B.S.distribution (B.P y) (B.packet y) s h) ∧
      ∀ j, let c := Q.toSupport j
        (T c).extension.toLinearMap = B.sign y j s • TensorProduct.map U.toLinearMap
          (((B.group y).model c.val).representation ε)

end Langlands.Endoscopy.Tempered
