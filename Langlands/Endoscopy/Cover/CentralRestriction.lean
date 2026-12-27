import Langlands.Endoscopy.Cover.RationalLift
import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Central characters on finite covers and restriction to tori -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v r s

/-- Pull a parameter back along a map of cocharacter groups. -/
def pullParameter {Γ B Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup B]
    [AddCommGroup Z] {β : Representation ℤ Γ B} {π : Representation ℤ Γ Z}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    (p : Representation.IntertwiningMap β π) {t : TwoCocycle π} (u₀ : ParameterCochain t q) :
    ParameterCochain (adjointCocycle p t) q :=
  ⟨⟨fun w => analyticPull p (u₀.val w), (analyticPull p).continuous.comp u₀.val.continuous⟩, by
    intro w w'
    change analyticPull p (u₀.val (w*w')) = _
    rw [u₀.property, map_mul, map_mul, analyticPull_smul]
    rfl⟩

/-- A character with the central kernel and Weil values descends to the finite
cover. The same genuine character restricts on every compatible torus lift
with the pulled-back parameter. -/
def CentralRestrictionStatement : Prop :=
  ∀ {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup Z] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {π : Representation ℤ Γ Z} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
    (P : TorusPresentation U H G T) (f : Representation.IntertwiningMap τ ρ)
    (c : Representation.IntertwiningMap ρ π) (h : ∀ n, c (f n) = 0)
    (L : TorusInput ρ q T) (J : TorusInput τ q U)
    (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
    (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)
    (t : TwoCocycle π) (u₀ : ParameterCochain t q)
    (n : ℕ) [NeZero n] (x : PontryaginDual (TwoCocycle π) →ₜ* rootsOfUnity n ℂ),
    Represents π x t →
    let F := L.fullRow f
    let E := P.extension F σ hσ
    let z := PontryaginDual.map (centralPair f c h)
    ∀ (hc : E.inl.range ≤ Subgroup.center _) (he : (changeKernel E hc z).inl.range ≤ Subgroup.center _)
      (μ : P.CoverGroup F σ hσ →ₜ* ℂˣ),
      (∀ k, μ (E.inl k) = Circle.toUnits (k (centralPair f c h t))) →
      (∀ (a : L.Total) (y : Pullback F.rightHom P.torus),
        y.val.1 = toFamily f q (MonoidHom.id _) L.llc L.ordinary a →
        HasWeilValue a (adjointCocycle c t) (fun w => AnalyticDual.character ρ
          (analyticPull c (u₀.val w))) (μ (P.quotientMap F σ hσ y))) →
      let X := finiteExtension (changeKernel E hc z) he x
      let j := (toFinitePushout (changeKernel E hc z) he x).comp (changeKernelMap E hc z)
      let lifts := fun θ : GenuineCharacter X.inl => ∀ y, θ.val (j y) = μ y
      (∃! θ, lifts θ) ∧
      ∀ θ, lifts θ →
      ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {α : Representation ℤ Γ A}
        {β : Representation ℤ Γ B} {R S : Type r} [CommGroup R] [CommGroup S]
        [TopologicalSpace R] [TopologicalSpace S] (d : S →* G)
        (p : Representation.IntertwiningMap β π) (V : TorusInput α q R) (I : TorusInput β q S)
        (D : PreimageTorus P d f c p L J V I),
        MaximalTorusLiftAt P d f c p L J V I D σ hσ h hc →
        DirectPushouts.{0} I.row I.central (changeKernel E hc z) (torusKernelHom p) d →
        let xp := x.comp (torusKernelHom p)
        let Y := finiteExtension I.row I.central xp
        let i := toFinitePushout I.row I.central xp
        let compat := fun g : FinitePushout I.row I.central xp →ₜ*
            FinitePushout (changeKernel E hc z) he x =>
          CartesianCover X Y d g.toMonoidHom ∧
          ∀ a, g (i (I.lift V D.xr D.r D.natural_r a)) =
            j (preimageLift P d f c p L J V I D σ hσ a)
        Represents β xp (adjointCocycle p t) ∧ (∃! g, compat g) ∧
        ∀ g, compat g → ∃ φ : GenuineCharacter Y.inl,
          φ.val = θ.val.comp g ∧ HasFiniteParameter Y i (pullParameter p u₀) φ

end Langlands.Endoscopy.Cover
