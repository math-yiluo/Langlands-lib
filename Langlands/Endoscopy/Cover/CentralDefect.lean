import Langlands.Endoscopy.Cover.EndoscopicPair
import Langlands.Endoscopy.Cover.HyperCocycle
import Langlands.Endoscopy.Cover.CoveredLGroup

/-! # The central cocycle of a lift of the adjoint coordinate -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v r s

section

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {N : Type r} [AddCommGroup N] {Y : Type s} [AddCommGroup Y]
  {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ Y} {υ : Representation ℤ Γ M}
  {f : τ.IntertwiningMap ρ}

/-- A normalized lift of the adjoint cochain in (2.6.2). -/
def IsAdjointLift (p : HyperCocycle f) (l : Γ → DualPoints Y) : Prop :=
  IsLocallyConstant l ∧ l 1 = 1 ∧ ∀ σ, adjointMap f (l σ) = HyperCocycle.snd f p σ

/-- The central cocycle has image `z · (∂l)⁻¹` in the dual torus. -/
def IsCentralFactor (g : ρ.IntertwiningMap υ) (p : HyperCocycle f)
    (l : Γ → DualPoints Y) (t : TwoCocycle υ) : Prop :=
  ∀ σ δ, adjointMap g (TwoCocycle.eval υ t (σ, δ)) =
    correctedFactor ρ (HyperCocycle.fst f p) l σ δ

/-- Read a locally constant central cochain over a parameter source. -/
def centralCochain {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    (b : Γ → AnalyticDual υ) (hb : IsLocallyConstant b) : C(W, AnalyticDual υ) :=
  ⟨b ∘ q, hb.continuous.comp q.continuous⟩

end

/-- The central factor and transition cochains for the system (2.6.2)
used in the endoscopic L-embedding (3.1.4). -/
def CentralDefectStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup M]
    {N : Type r} [AddCommGroup N] {Y : Type s} [AddCommGroup Y]
    {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ Y} {υ : Representation ℤ Γ M}
    (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap υ),
  IsLocallyConstant ρ → Function.Injective f.toLinearMap → Function.Surjective g.toLinearMap →
  LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap → ∀ p : HyperCocycle f,
    (∃ l, IsAdjointLift p l) ∧
    (∀ l, IsAdjointLift p l → ∃! t, IsCentralFactor g p l t) ∧
    ∀ l k, IsAdjointLift p l → IsAdjointLift p k →
      ∃! b : Γ → AnalyticDual υ, ∃ hb : IsLocallyConstant b, b 1 = 1 ∧
        (∀ σ, adjointMap g (AnalyticDual.character υ (b σ)) = (l σ)⁻¹ * k σ) ∧
        ∀ (t t' : TwoCocycle υ), IsCentralFactor g p l t → IsCentralFactor g p k t' →
          ∀ {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ),
            CoveredLGroup.IsTransition q t t' (centralCochain q b hb)

end Langlands.Endoscopy.Cover
