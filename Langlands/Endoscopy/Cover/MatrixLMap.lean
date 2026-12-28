import Langlands.Endoscopy.Cover.MatrixCorrection
import Langlands.Endoscopy.Cover.CentralDefect
import Langlands.Endoscopy.Cover.SectionTwist
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # The covered L-embedding of a full matrix subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Generic Parameter Multiplicative CoveredLGroup
open scoped SemidirectProduct

universe u

section

variable {Γ Y M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup Y] [AddCommGroup M]
  {B : MatrixLGroup Γ} {L : Subgroup (ComplexGL B.n × Γ)}
  {υ : Representation ℤ Γ M} {θ : Γ →* MulAut B.dual}
  {A : DualExtension υ (ContinuousMonoidHom.id Γ) (splitDualRow θ)}
  {t : TwoCocycle υ}

/-- Formula (3.1.4) as an equality in the ambient matrix group. -/
def IsMatrixLMap (j : DualPoints Y →* ComplexGL B.n) (m : Γ → ComplexGL B.n)
    (l : Γ → DualPoints Y) (ξ : CoveredLGroup A t →ₜ* L) : Prop :=
  ∀ x, (ξ x).val = (x.val.left.val * (j (l x.val.right))⁻¹ * m x.val.right, x.val.right)

/-- Comparison in the system (2.6.2), with the same map to the ambient group. -/
def MatrixLMapTransition {t' : TwoCocycle υ} {ρ : Representation ℤ Γ Y}
    (g : ρ.IntertwiningMap υ) (l k : Γ → DualPoints Y)
    (ξ : CoveredLGroup A t →ₜ* L) (ξ' : CoveredLGroup A t' →ₜ* L) : Prop :=
  ∃ b : Γ → AnalyticDual υ, ∃ hb : IsLocallyConstant b, b 1 = 1 ∧
    (∀ w, adjointMap g (AnalyticDual.character υ (b w)) = (l w)⁻¹ * k w) ∧
    IsTransition (ContinuousMonoidHom.id Γ) t t' (centralCochain (.id Γ) b hb) ∧
    ∃! T : CoveredLGroup A t ≃ₜ* CoveredLGroup A t',
      (∀ x, (T x).val = κ A (b (projection A t x)) * x.val) ∧ ∀ x, ξ' (T x) = ξ x

end

/-- The L-embedding for a full matrix subgroup with an endoscopic label and
an embedded dual torus cutting out the centre by the simple root equations. -/
def MatrixLMapStatement : Prop :=
  ∀ {Γ Y N M I : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T1Space Γ]
    [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M] {ρ : Representation ℤ Γ Y}
    {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ M}
    (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap υ)
    (e : Module.Basis I ℤ N) (π : Γ →* Equiv.Perm I)
    (B : MatrixLGroup Γ) (L : Subgroup (ComplexGL B.n × Γ))
    (j : DualPoints Y →* ComplexGL B.n) (m : Γ → ComplexGL B.n)
    (U : I → ℂ → ComplexGL B.n) (p : HyperCocycle f)
    (hj : ∀ a, j a ∈ B.dual) (hm : ∀ w, (m w, w) ∈ B.group),
    let J := matrixTorus B hj
    B.group ≤ L → IsLocallyConstant ρ → Function.Injective f.toLinearMap →
    Function.Surjective g.toLinearMap → LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap →
    IsEndoscopicLabel f e π j m U p → IsLocallyConstant m →
    (∀ w a, m w * j a * (m w)⁻¹ = j (dualAct ρ w a)) →
    (∀ a i r, j a * U i r * (j a)⁻¹ = U i ((a (ofAdd (f (e i))) : ℂ) * r)) →
    Topology.IsEmbedding (fun a : AnalyticDual ρ => J (AnalyticDual.character ρ a)) →
    (∀ h : B.dual, h ∈ Subgroup.center B.dual ↔ ∃ a, adjointMap f a = 1 ∧ J a = h) →
    (∃ l, IsAdjointLift p l) ∧
    ∃ (θ : Γ →* MulAut B.dual) (A : DualExtension υ (ContinuousMonoidHom.id Γ) (splitDualRow θ)),
      IsTopologicalGroup (B.dual ⋊[θ] Γ) ∧ (∀ t, Law A t) ∧
      (∀ z, A.center z = J (adjointMap g (AnalyticDual.character υ z))) ∧
      (∀ w a, θ w (J a) = J (dualAct ρ w a)) ∧
      ∀ l, IsAdjointLift p l →
        (∀ w, (matrixRow B hm).conjAct (matrixSection B hj hm l w) = θ w) ∧
        RootMultiplier U π (fun w => (j (l w))⁻¹ * m w) 1 ∧
        (∃! t, IsCentralFactor g p l t) ∧
        ∀ t, IsCentralFactor g p l t →
          (∃! ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ) ∧
          ∀ ξ : CoveredLGroup A t →ₜ* L, IsMatrixLMap j m l ξ →
            Topology.IsEmbedding ξ ∧ (L.subtype.comp ξ.toMonoidHom).range = B.group ∧
            (∀ h, (ξ (inl A t h)).val = (h.val,1)) ∧
            (∀ x, (ξ x).val.2 = projection A t x) ∧
            ∀ k, IsAdjointLift p k → ∀ t', IsCentralFactor g p k t' →
              ∀ ξ' : CoveredLGroup A t' →ₜ* L, IsMatrixLMap j m k ξ' →
                MatrixLMapTransition g l k ξ ξ'

end Langlands.Endoscopy.Cover
