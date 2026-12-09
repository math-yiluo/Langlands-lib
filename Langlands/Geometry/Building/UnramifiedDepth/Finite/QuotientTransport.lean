import Langlands.Geometry.Building.UnramifiedDepth.Finite.QuotientComposition

/-! # Transport of a comparison homomorphism along bijective upper maps -/

noncomputable section

universe u v

namespace Langlands.Geometry.Building.MoyPrasadHom

section Transport

variable {Γ Γ' : Type u} [Group Γ] [Group Γ']
  {V V' : Type v} [AddCommGroup V] [AddCommGroup V']
  {J Js : Subgroup Γ} {J' Js' : Subgroup Γ'}
  {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
  {f : Γ →* Γ'} {d : V →+ V'}

/-- Along bijections identifying the two pairs of filtrations, an upper
comparison can be pulled back to a comparison commuting on representatives. -/
theorem exists_commutes_of_bijective
    (hf : Function.Bijective f) (hd : Function.Bijective d)
    (hJ : ∀ g, f g ∈ J' ↔ g ∈ J) (hJs : ∀ g, f g ∈ Js' ↔ g ∈ Js)
    (hr : ∀ X, d X ∈ Lr' ↔ X ∈ Lr) (hs : ∀ X, d X ∈ Ls' ↔ X ∈ Ls)
    (φ : MoyPrasadHom J' Lr' Ls') (hφ : Function.Surjective φ)
    (hker : φ.ker = Js'.subgroupOf J') :
    ∃ ψ : MoyPrasadHom J Lr Ls, Function.Surjective ψ ∧
      ψ.ker = Js.subgroupOf J ∧ Commutes f d ψ φ := by
  let hJ₀ : ∀ g ∈ J, f g ∈ J' := fun g => (hJ g).mpr
  let hr₀ : ∀ X ∈ Lr, d X ∈ Lr' := fun X => (hr X).mpr
  let hs₀ : ∀ X ∈ Ls, d X ∈ Ls' := fun X => (hs X).mpr
  have hPoints : Function.Surjective (mapPoints hJ₀) := by
    intro g
    obtain ⟨x, hx⟩ := hf.surjective (g : Γ')
    exact ⟨⟨x, (hJ x).mp (by rw [hx]; exact g.2)⟩, Subtype.ext hx⟩
  have hQ : Function.Bijective (mapLieQuotient hr₀ hs₀) := by
    refine ⟨mapLieQuotient_injective_of_reflection hr₀ hs₀ (fun X _ => (hs X).mp), ?_⟩
    intro Z
    obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective Z
    obtain ⟨X, hX⟩ := hd.surjective (Y : V')
    refine ⟨QuotientAddGroup.mk ⟨X, (hr X).mp (by rw [hX]; exact Y.2)⟩, ?_⟩
    rw [mapLieQuotient_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext hX)
  let e := (AddEquiv.ofBijective (mapLieQuotient hr₀ hs₀) hQ).toMultiplicative
  let ψ := e.symm.toMonoidHom.comp (φ.comp (mapPoints hJ₀))
  have hψ (g : J) : e (ψ g) = φ (mapPoints hJ₀ g) := e.apply_symm_apply _
  refine ⟨ψ, e.symm.surjective.comp (hφ.comp hPoints), ?_, ?_⟩
  · ext g
    change ψ g = 1 ↔ (g : Γ) ∈ Js
    have hφg : φ (mapPoints hJ₀ g) = 1 ↔ f g ∈ Js' := by
      rw [← MonoidHom.mem_ker, hker]
      rfl
    constructor
    · intro hg
      apply (hJs g).mp
      apply hφg.mp
      rw [← hψ, hg, map_one]
    · intro hg
      apply e.injective
      rw [hψ, map_one]
      exact hφg.mpr ((hJs g).mpr hg)
  · apply (commutes_iff_comp_eq hJ₀ hr₀ hs₀).mpr
    exact MonoidHom.ext fun g => (hψ g).symm

end Transport

section Composition

variable {Γ₀ Γ₁ Γ₂ : Type u} [Group Γ₀] [Group Γ₁] [Group Γ₂]
  {V₀ V₁ V₂ : Type v} [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂]
  {J₀ : Subgroup Γ₀} {J₁ : Subgroup Γ₁} {J₂ : Subgroup Γ₂}
  {Lr₀ Ls₀ : AddSubgroup V₀} {Lr₁ Ls₁ : AddSubgroup V₁} {Lr₂ Ls₂ : AddSubgroup V₂}
  {f₀₁ : Γ₀ →* Γ₁} {f₁₂ : Γ₁ →* Γ₂} {d₀₁ : V₀ →+ V₁} {d₁₂ : V₁ →+ V₂}
  {φ₀ : MoyPrasadHom J₀ Lr₀ Ls₀} {φ₁ : MoyPrasadHom J₁ Lr₁ Ls₁}
  {φ₂ : MoyPrasadHom J₂ Lr₂ Ls₂}

/-- Representative squares compose when the source point and Lie vector may
be extended to the intermediate filtrations. -/
theorem commutes_comp
    (hJ : ∀ g ∈ J₀, f₀₁ g ∈ J₁) (hr : ∀ X ∈ Lr₀, d₀₁ X ∈ Lr₁)
    (h₀₁ : Commutes f₀₁ d₀₁ φ₀ φ₁) (h₁₂ : Commutes f₁₂ d₁₂ φ₁ φ₂) :
    Commutes (f₁₂.comp f₀₁) (d₁₂.comp d₀₁) φ₀ φ₂ := by
  intro g g' hg X Y hY hX
  let p : J₁ := ⟨f₀₁ g, hJ g g.2⟩
  let Z : Lr₁ := ⟨d₀₁ X, hr X X.2⟩
  exact h₁₂ p g' hg Z Y hY (h₀₁ g p rfl X Z rfl hX)

end Composition

end Langlands.Geometry.Building.MoyPrasadHom
