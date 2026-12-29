import Langlands.Endoscopy.Cover.MaximalTorus

/-! # Independence of the representative of a finite cover label -/

noncomputable section

namespace Langlands.Endoscopy.Cover

universe u v r s

/-- Changes between representatives of the same hypercocycle class
in the full torus presentation of the cover. -/
def LabelTransitionStatement : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
    (P : TorusPresentation U H G T) (f : τ.IntertwiningMap ρ)
    (L : TorusInput ρ q T) (J : TorusInput τ q U) (d : U →ₜ* T)
    (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
    (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap),
    IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ →
    let D := L.fullRow f
    let E := P.extension D σ hσ
    let i := P.scLift D σ hσ
    let j := (P.torusLift D σ hσ).comp
      (toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom
    ∀ (hc : E.inl.range ≤ Subgroup.center _) (n : ℕ) [NeZero n]
      (p p' : HyperCocycle f) (hp : p ^ n = 1) (hp' : p' ^ n = 1),
      hyperClass f p = hyperClass f p' →
      let x := hyperCharacter f p hp
      let x' := hyperCharacter f p' hp'
      let R := finiteExtension E hc x
      let R' := finiteExtension E hc x'
      let a := toFinitePushout E hc x
      let a' := toFinitePushout E hc x'
      ∃! F : FinitePushout E hc x ≃ₜ* FinitePushout E hc x',
        (∀ z, F (R.inl z) = R'.inl z) ∧
        (∀ y, R'.rightHom (F y) = R.rightHom y) ∧
        (∀ g, F (a (i g)) = a' (i g)) ∧
        ∀ t, F (a (j t)) = a' (j t)

end Langlands.Endoscopy.Cover
