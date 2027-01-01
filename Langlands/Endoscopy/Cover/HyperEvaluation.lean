import Langlands.Endoscopy.Cover.HyperParameter
import Langlands.Endoscopy.Cover.RelativeCharacter
import Langlands.Endoscopy.Cover.CentralEvaluation

/-! # Genuine characters on the finite cover of a hypercocycle -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v r s

/-- The two values specifying a character on the group cover from a torus
presentation. The torus lift starts at the universal torus cover. -/
def HasHyperParameter {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {f : τ.IntertwiningMap ρ} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T G : Type r} [CommGroup T] [Group G] [TopologicalSpace T]
    {A I : Type*} [Group A] [TopologicalSpace A] [Group I] {n : ℕ}
    (R : GroupExtension (rootsOfUnity n ℂ) A G) (i : I →* A) (L : TorusInput ρ q T)
    (j : L.Total →* A) {p : HyperCocycle f} (u : HyperParameter p q) (θ : GenuineCharacter R.inl) : Prop :=
  (∀ g, θ.val (i g) = 1) ∧ ∀ a, HasWeilValue a (HyperCocycle.fst f p)
    (fun w => AnalyticDual.character ρ (u.val.val w)) (θ.val (j a))

/-- Evaluate the corrected parameter on the actual finite pushout. It is
trivial on the simply connected lift, and the first coordinate controls the
finite torus restriction along every compatible morphism. -/
def HyperEvaluationStatement : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
    (P : TorusPresentation U H G T) (f : τ.IntertwiningMap ρ)
    (L : TorusInput ρ q T) (J : TorusInput τ q U) (d : U →ₜ* T),
    IsNaturalTorusLLC f q L.llc J.llc d →
    ∀ (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
      (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap),
      IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ →
      let D := L.fullRow f
      let E := P.extension D σ hσ
      ∀ (hc : E.inl.range ≤ Subgroup.center _) (n : ℕ) [NeZero n]
        (p : HyperCocycle f) (hp : p ^ n = 1) (u : HyperParameter p q),
        let x := hyperCharacter f p hp
        let R := finiteExtension E hc x
        let a := toFinitePushout E hc x
        let i := a.comp (P.scLift D σ hσ)
        let j := (a.comp (P.torusLift D σ hσ)).comp
          (toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom
        (∃! θ, HasHyperParameter R i L j u θ) ∧
        ∀ θ, HasHyperParameter R i L j u θ →
          ∀ {B : Type*} [Group B] [TopologicalSpace B]
            (S : GroupExtension (rootsOfUnity n ℂ) B T) (m : L.Total →* B)
            (k : B →ₜ* FinitePushout E hc x),
            (∀ z, k (S.inl z) = R.inl z) → (∀ y, k (m y) = j y) →
            ∃ χ : GenuineCharacter S.inl, χ.val = θ.val.comp k ∧ HasFiniteParameter S m u.val χ

end Langlands.Endoscopy.Cover
