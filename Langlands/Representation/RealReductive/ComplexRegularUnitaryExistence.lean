import Langlands.Representation.RealReductive.ComplexRegularUnitaryUniqueness
import Langlands.Representation.RealReductive.ComplexUnitaryPrincipalSeriesModelStatement

/-!
# The regular unitary representations of `GL_n(ℂ)` from a principal-series model

Given unitary Hilbert models of the unitary minimal principal series of `GL_n(ℂ)`
(`ComplexUnitaryPrincipalSeriesModelStatement`), the model of the principal series of the
regular characters `regularCharacter κ` has the infinitesimal character of `(-w₀κ, κ)`.
Together with uniqueness and `θ`-stability this gives all three parts of
`ComplexRegularUnitaryStatement n`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

variable {n : ℕ}

/-- The regular characters are unitary: their exponents vanish. -/
theorem exponent_re_of_mem_regular (κ : Fin n → ℤ) (d : ComplexCharacterData)
    (hd : d ∈ List.ofFn (regularCharacter κ)) : d.exponent.re = 0 := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hd
  simp only [regularCharacter, characterOfParams_exponent, Complex.zero_re]

/-- **Existence from a principal-series model.** -/
theorem regularUnitary_exists_of_model (hM : ComplexUnitaryPrincipalSeriesModelStatement)
    (κ : Fin n → ℤ) (hκ : StrictAnti κ) :
    ∃ P : ComplexGroupRepresentation n,
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) := by
  obtain ⟨P, S, -, hL⟩ := hM n (List.ofFn (regularCharacter κ)) (List.length_ofFn)
    (exponent_re_of_mem_regular κ)
  exact ⟨P, hasInfinitesimalCharacterOfWeight_of_model κ hκ P S hL⟩

/-- **The three parts of `ComplexRegularUnitaryStatement n` from a principal-series model.** -/
theorem complexRegularUnitary_of_model (hM : ComplexUnitaryPrincipalSeriesModelStatement)
    (n : ℕ) : ComplexRegularUnitaryStatement n :=
  fun κ hκ => ⟨regularUnitary_exists_of_model hM κ hκ, regularUnitary_unique κ hκ,
    fun σ J hJ hσ P hP => regularUnitary_twist κ hκ σ J hJ hσ P hP⟩

end Langlands.RealReductive.ComplexGroupGK
