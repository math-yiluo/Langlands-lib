import Langlands.Endoscopy.Cover.CentralDefect
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # Character parameters of a hypercocycle in central coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

universe u v

section
variable {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup Y]
  [AddCommGroup N] [AddCommGroup M] {ρ : Representation ℤ Γ Y}
  {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ M} {f : τ.IntertwiningMap ρ}
  {W : Type v} [Group W] [TopologicalSpace W]

/-- A torus cochain at the first coordinate whose corrected restriction to
the simply connected torus is identically one. -/
abbrev HyperParameter (p : HyperCocycle f) (q : W →ₜ* Γ) :=
  {v : ParameterCochain (HyperCocycle.fst f p) q //
    ∀ w, analyticPull f (v.val w) * analyticCorrection f p (q w) = 1}

/-- Pulling the central parameter to the torus recovers the hypercocycle
parameter multiplied by the chosen lift of the second coordinate. -/
def IsHyperComparison (g : ρ.IntertwiningMap υ) (p : HyperCocycle f) (l : Γ → DualPoints Y)
    {q : W →ₜ* Γ} {t : TwoCocycle υ} (e : ParameterCochain t q ≃ HyperParameter p q) : Prop :=
  ∀ u w, analyticPull g (u.val w) = (e u).val.val w * (AnalyticDual.character ρ).symm (l (q w))

end

/-- Character cochains at every central presentation biject with one space
of cochains for the pair. Changes of presentation act by the transition of
the covered L-group. No equality of orders of the two labels is required. -/
def HyperParameterStatement : Prop :=
  ∀ {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup Y] [AddCommGroup N]
    [AddCommGroup M] {ρ : Representation ℤ Γ Y} {τ : Representation ℤ Γ N}
    {υ : Representation ℤ Γ M} (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap υ),
    Function.Surjective g.toLinearMap → LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap →
    ∀ {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ) (p : HyperCocycle f)
      (l : Γ → DualPoints Y) (t : TwoCocycle υ), IsAdjointLift p l → IsCentralFactor g p l t →
      (∃! e : ParameterCochain t q ≃ HyperParameter p q, IsHyperComparison g p l e) ∧
      ∀ (e : ParameterCochain t q ≃ HyperParameter p q), IsHyperComparison g p l e →
        ∀ (k : Γ → DualPoints Y) (t' : TwoCocycle υ), IsAdjointLift p k → IsCentralFactor g p k t' →
        ∀ (e' : ParameterCochain t' q ≃ HyperParameter p q), IsHyperComparison g p k e' →
          ∀ b : C(W, AnalyticDual υ),
            (∀ w, adjointMap g (AnalyticDual.character υ (b w)) = (l (q w))⁻¹ * k (q w)) →
            CoveredLGroup.IsTransition q t t' b ∧
            ∀ u u', e u = e' u' ↔ ∀ w, u'.val w = u.val w * b w

end Langlands.Endoscopy.Cover
