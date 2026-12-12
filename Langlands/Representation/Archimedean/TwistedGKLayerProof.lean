import Langlands.Representation.Archimedean.TwistedGKLayerStatement

/-! # Proof of the dichotomy for a minimal twisted layer -/

set_option autoImplicit false

namespace Langlands.Archimedean

universe uK uL uV

attribute [local instance 100] LieRing.ofAssociativeRing

theorem twistedGKLayer : TwistedGKLayerStatement.{uK, uL, uV} := by
  intro K _ L _ _ V _ _ hV ρ π I hI hMap hWf hMin
  let t (W : GKStableSubspaces ρ π) : GKStableSubspaces ρ π := ⟨W.val.map I, hMap W⟩
  have hComp : I.comp I = LinearMap.id := LinearMap.ext hI
  have ht (W : GKStableSubspaces ρ π) : t (t W) = W := by
    apply Subtype.ext
    change (W.val.map I).map I = W.val
    rw [← Submodule.map_comp, hComp, Submodule.map_id]
  have hMono : Monotone t := fun _ _ h => Submodule.map_mono h
  have hTop : (⊤ : GKStableSubspaces ρ π) ≠ ⊥ := by
    intro he
    exact top_ne_bot (congrArg Subtype.val he : (⊤ : Submodule ℂ V) = ⊥)
  obtain ⟨U, hU, hMinimal⟩ :=
    hWf.has_min {W : GKStableSubspaces ρ π | W ≠ ⊥} ⟨⊤, hTop⟩
  change U ≠ ⊥ at hU
  have heq (W : GKStableSubspaces ρ π) (hne : W ≠ ⊥) (hle : W ≤ U) : W = U :=
    eq_of_le_of_not_lt hle (hMinimal W hne)
  by_cases hUtop : U = ⊤
  · left
    refine ⟨hV, fun W hK hX => ?_⟩
    let W' : GKStableSubspaces ρ π := ⟨W, hK, hX⟩
    by_cases hW : W' = ⊥
    · exact Or.inl (congrArg Subtype.val hW)
    · have hle : W' ≤ U := hUtop ▸ le_top
      exact Or.inr (congrArg Subtype.val ((heq W' hW hle).trans hUtop))
  · have hinf : U ⊓ t U = ⊥ := by
      by_contra hn
      have h := heq (U ⊓ t U) hn inf_le_left
      have hle : U ≤ t U := h.ge.trans inf_le_right
      have hIle := hMono hle
      rw [ht] at hIle
      rcases hMin U hIle with hbot | htop
      · exact hU hbot
      · exact hUtop htop
    have hsup : U ⊔ t U = ⊤ := by
      have hle : t (U ⊔ t U) ≤ U ⊔ t U := by
        change (U.val ⊔ (t U).val).map I ≤ U.val ⊔ (t U).val
        rw [Submodule.map_sup]
        change (t U).val ⊔ (t (t U)).val ≤ U.val ⊔ (t U).val
        rw [ht, sup_comm]
      rcases hMin (U ⊔ t U) hle with hbot | htop
      · exact (hU (le_bot_iff.mp (hbot ▸ le_sup_left))).elim
      · exact htop
    exact Or.inr ⟨U, disjoint_iff_inf_le.mpr (congrArg Subtype.val hinf).le,
      codisjoint_iff_le_sup.mpr (congrArg Subtype.val hsup).ge⟩

end Langlands.Archimedean
