import Langlands.Representation.Character.ShiftedCharacterInterpolation

/-! # Dedekind independence on a translated submonoid -/

set_option autoImplicit false

namespace Langlands.Character

theorem shiftedCharacterInterpolation (T : Type*) [Monoid T] (K : Type*) [Field K] :
    ShiftedCharacterInterpolation T K := by
  intro C hC z φ
  let r : (T →* Kˣ) → (C →* K) := fun χ => (Units.coeHom K).comp (χ.comp C.subtype)
  have hr : Function.Injective r := by
    intro χ ψ h
    have he (y : T) (hy : y ∈ C) : χ y = ψ y :=
      Units.ext (DFunLike.congr_fun h (⟨y, hy⟩ : C))
    ext x
    obtain ⟨y, hy, hyx⟩ := hC x
    have hxy := he _ hyx
    rw [map_mul, map_mul, he _ hy] at hxy
    exact congrArg Units.val (mul_left_cancel hxy)
  have hli := (linearIndependent_monoidHom C K).comp r hr
  let b := Module.Basis.span hli
  let a := fun χ : T →* Kˣ => φ χ / (χ z : K)
  obtain ⟨L, hL⟩ := (b.constr K a).exists_extend
  refine ⟨L, fun χ => ?_⟩
  have hrχ : L (r χ) = a χ := by
    have he := DFunLike.congr_fun hL (b χ)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply] at he
    simpa only [b, Module.Basis.coe_span_apply, Function.comp_apply] using he
  have hz : (fun t : C => (χ (z * t.val) : K)) = (χ z : K) • (r χ : C → K) := by
    funext t
    rw [map_mul, Units.val_mul]
    rfl
  rw [hz, map_smul, hrχ, smul_eq_mul]
  exact mul_div_cancel₀ _ (χ z).ne_zero

end Langlands.Character
