import Langlands.Endoscopy.Cover.MaximalTorus
import Langlands.Endoscopy.Cover.WeilEvaluation

/-! # Central parameters on the cover from a torus presentation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v r s

/-- Evaluate a central parameter on the full torus cover, then descend
through the lifted presentation. On the kernel the character evaluates
the central hypercocycle, and on the simply connected lift it is trivial. -/
def CentralEvaluationStatement : Prop :=
  ∀ {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup Z] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {π : Representation ℤ Γ Z} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
    (P : TorusPresentation U H G T)
    (f : Representation.IntertwiningMap τ ρ) (c : Representation.IntertwiningMap ρ π)
    (hc : ∀ n, c (f n) = 0)
    (L : TorusInput ρ q T) (J : TorusInput τ q U)
    (d : U →ₜ* T), IsNaturalTorusLLC f q L.llc J.llc d →
    ∀ (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
      (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap),
      IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ →
      ∀ (t : TwoCocycle π) (u₀ : ParameterCochain t q),
        let D := L.fullRow f
        let E := P.extension D σ hσ
        let a := centralPair f c hc t
        let coord := fun w => AnalyticDual.character ρ (analyticPull c (u₀.val w))
        let eval := fun χ : FamilyCover f q (MonoidHom.id _) L.llc L.ordinary →ₜ* ℂˣ =>
          (∀ k, χ (D.inl k) = Circle.toUnits (k a)) ∧
          ∀ p : L.Total, HasWeilValue p (adjointCocycle c t) coord
            (χ (toFamily f q (MonoidHom.id _) L.llc L.ordinary p))
        (∃! χ, eval χ) ∧
        ∀ χ, eval χ →
          (∀ b, χ (σ b) = 1) ∧
          let descends := fun μ : P.CoverGroup D σ hσ →ₜ* ℂˣ =>
            ∀ y : Pullback D.rightHom P.torus, μ (P.quotientMap D σ hσ y) = χ y.val.1
          (∃! μ, descends μ) ∧
          ∀ μ, descends μ →
            (∀ k, μ (E.inl k) = Circle.toUnits (k a)) ∧
            (∀ g, μ (P.scLift D σ hσ g) = 1) ∧
            ∀ y, μ (P.torusLift D σ hσ y) = χ y

end Langlands.Endoscopy.Cover
