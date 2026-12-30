import Langlands.Endoscopy.Cover.MatrixLMap
import Langlands.Endoscopy.Cover.Retwist

/-! # The map on fundamental groups from a common dual torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Generic Parameter CoveredLGroup
open scoped SemidirectProduct

universe u

/-- The ambient centre determines a quotient map on the two lattices even
when their actions on the common torus differ. The same map makes the
matrix embedding compatible with the ambient central twist. -/
def CommonCenterStatement : Prop :=
  ∀ {Γ Y M N : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup Y] [AddCommGroup M] [AddCommGroup N]
    {ρ ρ' : Representation ℤ Γ Y} {υ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (g : ρ.IntertwiningMap υ) (h : ρ'.IntertwiningMap τ)
    (B : MatrixLGroup Γ) (L : Subgroup (ComplexGL B.n × Γ))
    (hL : _root_.IsConnected ((fun a => (a, (1 : Γ))) ⁻¹' (L : Set (ComplexGL B.n × Γ))))
    (le : B.group ≤ L) (j : DualPoints Y →* ComplexGL B.n)
    (m : Γ → ComplexGL B.n) (hm : ∀ w, (m w, w) ∈ B.group),
    let G : MatrixLGroup Γ := ⟨B.n,L,hL⟩
    ∀ (θ : Γ →* MulAut B.dual) (A : DualExtension τ (ContinuousMonoidHom.id Γ) (splitDualRow θ))
      (E : DualExtension υ (ContinuousMonoidHom.id Γ) (matrixRow G (fun w => le (hm w)))),
    Function.Surjective g.toLinearMap → Function.Surjective h.toLinearMap →
    Function.Injective j → (∀ a, j a ∈ B.dual) →
    (∀ w a, m w * j a * (m w)⁻¹ = j (dualAct ρ' w a)) →
    (∀ z, (A.center z).val = j (adjointMap h (AnalyticDual.character τ z))) →
    (∀ z, (E.center z).val = j (adjointMap g (AnalyticDual.character υ z))) →
    LinearMap.ker h.toLinearMap ≤ LinearMap.ker g.toLinearMap ∧
    (∀ w y, ρ' w y - ρ w y ∈ LinearMap.ker g.toLinearMap) ∧
    (∃! i : τ.IntertwiningMap υ, ∀ y, i (h y) = g y) ∧
    ∀ i : τ.IntertwiningMap υ, (∀ y, i (h y) = g y) →
      Function.Surjective i.toLinearMap ∧ Topology.IsEmbedding (analyticPull i) ∧
      (∀ z, (A.center (analyticPull i z)).val = (E.center z).val) ∧
      ∀ (t : TwoCocycle τ) (ξ : CoveredLGroup A t →ₜ* L), Topology.IsEmbedding ξ →
        (∀ a, (ξ (inl A t a)).val = (a.val,1)) →
        (∀ x, (ξ x).val.2 = projection A t x) → RespectsAmbientCenter i A E t ξ

end Langlands.Endoscopy.Cover
