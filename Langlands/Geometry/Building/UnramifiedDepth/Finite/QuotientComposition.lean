import Langlands.Geometry.Building.KPMoyPrasadComparisonSquares

/-! # Cancellation of a common upper Moy–Prasad comparison -/

noncomputable section

universe u v

namespace Langlands.Geometry.Building.MoyPrasadHom

variable {V₀ V₁ V₂ : Type v} [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂]
  {Lr₀ Ls₀ : AddSubgroup V₀} {Lr₁ Ls₁ : AddSubgroup V₁} {Lr₂ Ls₂ : AddSubgroup V₂}
  {d₀₁ : V₀ →+ V₁} {d₁₂ : V₁ →+ V₂}

/-- Reflection of the deeper lattice on the shallower lattice makes the induced quotient
map injective. -/
theorem mapLieQuotient_injective_of_reflection
    (hr : ∀ X ∈ Lr₁, d₁₂ X ∈ Lr₂) (hs : ∀ X ∈ Ls₁, d₁₂ X ∈ Ls₂)
    (hreflect : ∀ X ∈ Lr₁, d₁₂ X ∈ Ls₂ → X ∈ Ls₁) :
    Function.Injective (mapLieQuotient hr hs) := by
  apply (injective_iff_map_eq_zero (mapLieQuotient hr hs)).mpr
  intro q hq
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [mapLieQuotient_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq
  exact (QuotientAddGroup.eq_zero_iff X).mpr (hreflect X X.2 hq)

variable {Γ₀ Γ₁ Γ₂ : Type u} [Group Γ₀] [Group Γ₁] [Group Γ₂]
  {J₀ : Subgroup Γ₀} {J₁ : Subgroup Γ₁} {J₂ : Subgroup Γ₂}
  {f₀₁ : Γ₀ →* Γ₁} {f₁₂ : Γ₁ →* Γ₂}

/-- If both lower homomorphisms agree with a common upper comparison and the upper
Lie quotient map from level one is injective, then the lower square commutes. -/
theorem commutes_of_comp
    (hJ₀₁ : ∀ g ∈ J₀, f₀₁ g ∈ J₁) (hJ₁₂ : ∀ g ∈ J₁, f₁₂ g ∈ J₂)
    (hr₀₁ : ∀ X ∈ Lr₀, d₀₁ X ∈ Lr₁) (hr₁₂ : ∀ X ∈ Lr₁, d₁₂ X ∈ Lr₂)
    (hs₀₁ : ∀ X ∈ Ls₀, d₀₁ X ∈ Ls₁) (hs₁₂ : ∀ X ∈ Ls₁, d₁₂ X ∈ Ls₂)
    (hreflect : ∀ X ∈ Lr₁, d₁₂ X ∈ Ls₂ → X ∈ Ls₁)
    {φ₀ : MoyPrasadHom J₀ Lr₀ Ls₀} {φ₁ : MoyPrasadHom J₁ Lr₁ Ls₁}
    {φ₂ : MoyPrasadHom J₂ Lr₂ Ls₂}
    (h₀₂ : Commutes (f₁₂.comp f₀₁) (d₁₂.comp d₀₁) φ₀ φ₂)
    (h₁₂ : Commutes f₁₂ d₁₂ φ₁ φ₂) :
    Commutes f₀₁ d₀₁ φ₀ φ₁ := by
  have hJ₀₂ : ∀ g ∈ J₀, (f₁₂.comp f₀₁) g ∈ J₂ :=
    fun g hg => hJ₁₂ _ (hJ₀₁ g hg)
  have hr₀₂ : ∀ X ∈ Lr₀, (d₁₂.comp d₀₁) X ∈ Lr₂ :=
    fun X hX => hr₁₂ _ (hr₀₁ X hX)
  have hs₀₂ : ∀ X ∈ Ls₀, (d₁₂.comp d₀₁) X ∈ Ls₂ :=
    fun X hX => hs₁₂ _ (hs₀₁ X hX)
  have hu := (commutes_iff_comp_eq hJ₁₂ hr₁₂ hs₁₂).mp h₁₂
  have hv := (commutes_iff_comp_eq hJ₀₂ hr₀₂ hs₀₂).mp h₀₂
  apply (commutes_iff_comp_eq hJ₀₁ hr₀₁ hs₀₁).mpr
  apply MonoidHom.ext
  intro g
  have hq : Function.Injective (mapLieQuotient hr₁₂ hs₁₂).toMultiplicative :=
    mapLieQuotient_injective_of_reflection hr₁₂ hs₁₂ hreflect
  apply hq
  calc
    _ = φ₂ (mapPoints hJ₁₂ (mapPoints hJ₀₁ g)) :=
      (DFunLike.congr_fun hu (mapPoints hJ₀₁ g)).symm
    _ = (mapLieQuotient hr₀₂ hs₀₂).toMultiplicative (φ₀ g) := DFunLike.congr_fun hv g
    _ = _ := by
      obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ₀ g))
      have hX' : φ₀ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := hX.symm
      rw [MonoidHom.comp_apply, hX']
      rfl

end Langlands.Geometry.Building.MoyPrasadHom
