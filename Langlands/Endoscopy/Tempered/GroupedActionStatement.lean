import Langlands.Endoscopy.Tempered.GroupedComponentStatement
import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.CoTempered.PairedExtension

/-! # Recovering the paired extension on a grouped tempered Levi -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable HarmonicAnalysis BaseChange
open Whittaker CoTempered CoTempered.PairedExtension Parameter Parameter.LocalKind
open scoped Classical TensorProduct
universe u v w i g r o a h

set_option maxHeartbeats 2600000 in
/-- Use the full GL product as the first factor of the binary Levi model.
The tests see one component at an even orthogonal residual group. -/
def GroupedActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : GroupedLevi B x) {V : Type h} [Group V] [TopologicalSpace V]
    {τ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_C : B.TensorCatalog τ)
    (_A : PacketCoordinates B), B.Presents x → B.Presents p.residual → x.G.Tempered x.ψ →
    let y := p.residual
    let Q := B.packet y
    y.G.Smaller x.G ∧ (∀ j, p.width j < x.G.degree) ∧ y.G.Tempered y.ψ ∧ (B.P y).sArthur = 0 ∧
    ∀ {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
      (M : Model B y (B.group x) X gl) (θ : X.X ≃ₜ* X.X) (ε : (B.group y).X),
      M.Lifts θ.toMulEquiv ε →
      let π := (X.model gl).representation
      (Nonempty Q.Occ → Nonempty (Extension θ.toMulEquiv π)) ∧
      ∀ (U : Extension θ.toMulEquiv π) (s : A (B.P y).I),
        (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
        B.S.ReferenceComponents Q → (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
        let Φ := twistedDistribution X.haar π gl.property U.toLinearMap
        let L := fun f h => M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h)
        ∀ f₀, Φ f₀ ≠ 0 →
        (∀ h, B.S.Support (B.P y) s h →
          ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
            (n ≠ 1 → ECR.Parabolic.TensorRelation Q (D.E y s) n) ∧
            L f₀ h = Φ f₀ * ∑ j, (D.E y s).value (k j)) →
        (B.C.kind (B.P y).group = .evenO →
          (∀ h, B.S.OnComponent ((B.P y).family.det s + 1) h → L f₀ h = 0) ∨
          (ε ^ 2 = 1 ∧ (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) ∧
            (∃ ℓ : Module.Dual ℂ (X.model gl), ℓ ≠ 0 ∧ ℓ.comp U.toLinearMap = ℓ) ∧
            ∀ c, ∃ n : ℕ, 0 < n ∧ (M.op c).extension.toLinearMap ^ n = 1)) →
        (∀ f h, L f h = Φ f * B.S.distribution (B.P y) Q s h) ∧
        ∀ k : Q.Occ, let c := Q.toSupport k
          M.ActsBy c (B.sign y k s • TensorProduct.map U.toLinearMap
            (((B.group y).model c.val).representation ε)) ∧
          ∀ (H : Subgroup (B.group y).X) (ξ : H →* ℂˣ), SignedResidualGeneric B y D s ε H ξ →
          ∀ (N : Subgroup (X.X × (B.group y).X)) (χ : N →* ℂˣ),
            (∀ h : H, ∃ a : N, a.val = (1,h.val) ∧ χ a = ξ h) →
            (∀ ℓ : Module.Dual ℂ (X.model gl),
              (∀ a : N, a.val.2 = 1 → ∀ v, ℓ (π a.val.1 v) = (χ a : ℂ) * ℓ v) →
              ℓ.comp U.toLinearMap = ℓ) →
            ∀ Ω : functionals N χ (levi B y gl c),
              Ω.val.comp (M.op c).extension.toLinearMap = Ω.val

end Langlands.Endoscopy.Tempered

