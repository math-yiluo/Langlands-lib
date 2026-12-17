import Langlands.Endoscopy.LocalDuality.KappaCharacter
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity

/-! # Local torus duality in equivariant cocharacter coordinates -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v w

section Transport

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

private theorem pullback_inverse (L : ρ.Equiv τ) (κ : fixedDual ρ) :
    fixedDualPullback L.toIntertwiningMap (fixedDualPullback L.symm.toIntertwiningMap κ) = κ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change κ.val (ofAdd (L.symm (L x.toAdd))) = κ.val (ofAdd x.toAdd)
  rw [L.symm_apply_apply]

/-- An equivariant chart identifies the components, with representatives
related by the coordinate formula. -/
private theorem transport_components (L : ρ.Equiv τ) :
    ∃ p : Components ρ ≃* Components τ, ∀ κ : fixedDual ρ, ∃ ξ : fixedDual τ,
      (∀ ν, ξ.val (ofAdd (L ν)) = κ.val (ofAdd ν)) ∧
      p (component ρ κ) = component τ ξ := by
  let e : fixedDual ρ ≃* fixedDual τ :=
    { fixedDualPullback L.symm.toIntertwiningMap with
      invFun := fixedDualPullback L.toIntertwiningMap
      left_inv := pullback_inverse L
      right_inv := pullback_inverse L.symm }
  have he : Continuous e := continuous_fixedDualPullback L.symm.toIntertwiningMap
  have hi : Continuous e.symm := continuous_fixedDualPullback L.toIntertwiningMap
  have hmap : (Subgroup.connectedComponentOfOne (fixedDual ρ)).map e.toMonoidHom =
      Subgroup.connectedComponentOfOne (fixedDual τ) := by
    have hf := he.mapsTo_connectedComponent 1
    have hb := hi.mapsTo_connectedComponent 1
    rw [map_one] at hf hb
    apply le_antisymm
    · rintro _ ⟨κ, hκ, rfl⟩
      exact hf hκ
    · intro ξ hξ
      exact ⟨e.symm ξ, hb hξ, e.apply_symm_apply ξ⟩
  refine ⟨QuotientGroup.congr _ _ e hmap, fun κ => ⟨e κ, ?_, rfl⟩⟩
  intro ν
  exact congrArg (fun ξ' : fixedDual ρ => ξ'.val (ofAdd ν)) (e.symm_apply_apply κ)

end Transport

/-- Transport the normalized torus characters along a cocharacter chart.
Changing the chart and parameter together preserves the intrinsic character. -/
theorem kappaCharacter : KappaCharacterStatement.{u,v} := by
  intro hdual F K _ _ _ _ _ _ _ T hT Y _ ρ L hL
  obtain ⟨d, hd, _⟩ := (hdual F K T hT).1.2.2.2
  let A : ρ.Equiv (torusAction F K T) := Representation.Equiv.mk L
    (fun σ => LinearMap.ext fun ν => (hL σ ν).symm)
  obtain ⟨p, hp⟩ := transport_components A
  let e := p.trans d
  have hchar (κ : fixedDual ρ) (χ : TorusH1 F K T →* ℂˣ) :
      IsKappaCharacter F K T L κ.val χ ↔ χ = e (component ρ κ) := by
    obtain ⟨ξ, hξ, hc⟩ := hp κ
    change (∀ ν, ξ.val (ofAdd (L ν)) = κ.val (ofAdd ν)) at hξ
    change _ ↔ χ = d (p (component ρ κ))
    rw [hc]
    constructor
    · rintro ⟨ξ', hξ', hval⟩
      have heq : ξ' = ξ := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change ξ'.val (ofAdd x.toAdd) = ξ.val (ofAdd x.toAdd)
        obtain ⟨ν, hν⟩ := L.surjective x.toAdd
        rw [← hν, hξ', hξ]
      subst ξ'
      exact MonoidHom.ext fun x => (hval x _).mpr ((hd ξ x _).mp rfl)
    · rintro rfl
      exact ⟨ξ, hξ, hd ξ⟩
  constructor
  · refine ⟨e, fun κ => (hchar κ _).mpr rfl, ?_⟩
    intro e' he'
    apply MulEquiv.ext
    intro c
    have hs : Function.Surjective (component ρ) := QuotientGroup.mk'_surjective _
    obtain ⟨κ, rfl⟩ := hs c
    exact (hchar κ _).mp (he' κ)
  · intro κ
    refine ⟨⟨e (component ρ κ), (hchar κ _).mpr rfl, fun χ => (hchar κ χ).mp⟩, ?_⟩
    intro q L' κ' hL' hκ' χ
    unfold IsKappaCharacter
    apply exists_congr
    intro ξ
    apply and_congr_left'
    constructor
    · intro h ν
      obtain ⟨ν', rfl⟩ := q.surjective ν
      rw [← hL', h, hκ']
    · intro h ν
      rw [hL', hκ', h]

end Langlands.Endoscopy.LocalDuality
