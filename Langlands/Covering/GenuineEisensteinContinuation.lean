import Langlands.Global.AdelicGLIwasawa
import Langlands.Global.IdeleAbsoluteValue

/-!
# Flat families of sections and conjugate characters for Eisenstein series on a cover

Let `p : E →* GL_r(𝔸_K)` be a group over the adelic general linear group. This module defines the
data in which the meromorphic continuation and the functional equations of Eisenstein series
induced from the Borel subgroup are stated:

* `IsBorelIwasawaDiagonal x t`: some Iwasawa factorization `x = β κ`, with `β` upper triangular and
  `κ` in the standard compact subgroup, has the ideles `t` on the diagonal of `β`;
* `borelHeightCharacter ν t = ∏ᵢ ‖tᵢ‖^{νᵢ}` for `ν ∈ ℂʳ`, so that `g ↦ borelHeightCharacter ν t`,
  for `t` as above with `x = p(g)`, is the function `g ↦ exp ⟨ν, H(p(g))⟩` of the Iwasawa height `H`;
* `IsFlatBorelFamily p f₀ F`: `F ν = exp ⟨ν, H(p(·))⟩ f₀` for every `ν ∈ ℂʳ`, the flat family of
  sections through `f₀`;
* `IsConjugateCharacter x χ χ'`: `x` normalizes the subgroup `M` of `E`, and the character `χ'`
  of `M` is the conjugate of `χ` by `x`, `χ' = χ ∘ (m ↦ x⁻¹ m x)` on the whole of `M`.

The twists `ν ∈ ℂʳ` are arbitrary complex exponents of the `r` diagonal coordinates; the
specializations to the parameters of the cited sources (the subspace `∑ᵢ νᵢ = 0`) are described
in the paired page.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField
open scoped NNReal

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- Some Iwasawa factorization `x = β κ` of `x ∈ GL_r(𝔸_K)`, with `β` upper triangular and `κ` in
the standard compact subgroup (`PrimitiveAdelicHeight.IsStandardIwasawaFactorization`), has the
ideles `t` on the diagonal of `β`. Every `x` has such a factorization, and the idele norms `‖tᵢ‖` do
not depend on it. -/
def IsBorelIwasawaDiagonal (x : AdelicGL K r) (t : Fin r → Ideles K) : Prop :=
  ∃ β κ : AdelicGL K r, PrimitiveAdelicHeight.IsStandardIwasawaFactorization K r x β κ ∧
    ∀ i, (β : Matrix (Fin r) (Fin r) (Adeles K)) i i = (t i : Adeles K)

/-- The value `∏ᵢ ‖tᵢ‖^{νᵢ}` of the unramified character `ν ∈ ℂʳ` of the diagonal torus at the
ideles `t`, where `‖·‖` is the idele norm. -/
def borelHeightCharacter (ν : Fin r → ℂ) (t : Fin r → Ideles K) : ℂ :=
  ∏ i, (((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) : ℂ) ^ ν i

variable {E : Type v} [Group E]

/-- `F` is the flat family of functions through `f₀`: `F ν g = exp ⟨ν, H(p(g))⟩ f₀(g)` for every
`ν ∈ ℂʳ` and `g ∈ E`, where `H` is the Iwasawa height of `GL_r(𝔸_K)` for the Borel subgroup,
`exp ⟨ν, H(x)⟩ = ∏ᵢ ‖tᵢ‖^{νᵢ}` for the diagonal `t` of an Iwasawa factorization of `x`. -/
def IsFlatBorelFamily (p : E →* AdelicGL K r) (f₀ : E → ℂ) (F : (Fin r → ℂ) → E → ℂ) : Prop :=
  ∀ (ν : Fin r → ℂ) (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
    F ν g = borelHeightCharacter ν t * f₀ g

/-- The character `χ'` of the subgroup `M` is the conjugate of `χ` by `x`: `x` lies in the
normalizer of `M` (`m ∈ M ↔ x m x⁻¹ ∈ M`), and `χ' = χ ∘ (m ↦ x⁻¹ m x)` as characters of `M`, where
`m ↦ x⁻¹ m x` is the automorphism of `M` given by the element `x⁻¹` of the normalizer
(`Subgroup.normalizerMonoidHom`). -/
def IsConjugateCharacter {M : Subgroup E} (x : E) (χ χ' : M →* ℂˣ) : Prop :=
  ∃ hx : x ∈ Subgroup.normalizer (M : Set E),
    χ' = χ.comp (M.normalizerMonoidHom (⟨x, hx⟩ : Subgroup.normalizer (M : Set E))⁻¹).toMonoidHom

/-- The values of conjugate characters: if `χ'` is the conjugate of `χ` by `x`, then
`χ'(m) = χ(x⁻¹ m x)` for every `m ∈ M`. -/
theorem IsConjugateCharacter.apply_eq {M : Subgroup E} {x : E} {χ χ' : M →* ℂˣ}
    (h : IsConjugateCharacter x χ χ') {m m₀ : M} (hm : (m₀ : E) = x⁻¹ * m * x) :
    χ' m = χ m₀ := by
  obtain ⟨hx, rfl⟩ := h
  rw [MonoidHom.comp_apply]
  congr 1
  apply Subtype.ext
  rw [hm]
  simp

end Langlands.Covering.GenuineAutomorphic
