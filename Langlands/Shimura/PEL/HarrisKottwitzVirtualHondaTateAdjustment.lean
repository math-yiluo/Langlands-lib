import Langlands.Global.AdelicFunctoriality.Finite
import WeilConjectures.ZetaLinearAlgebra.WeilNumbers

/-! # Adjustment of the virtual generator to a Weil number -/

open NumberField IsDedekindDomain
open scoped NumberField ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- In a field carrying complex conjugation, separate the `p`-part of the
virtual generator after passing to a positive power. -/
def VirtualWeilAdjustmentStatement
    (M : Type) [Field M] [NumberField M] (j : M ≃+* M)
    (p r : ℕ) [Fact p.Prime] (g : Mˣ) : Prop :=
  0 < r →
  (∀ (τ : M →+* ℂ) x, τ (j x) = conj (τ x)) →
  (∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 →
    v.valuation M (g : M) ≤ 1 ∧
    v.valuation M ((g : M) * j g) = v.valuation M (p : M) ^ r) →
  ∃ (s : ℕ) (π t : Mˣ), 0 < s ∧ g ^ s = π * t ∧
    (π : M) * j π = (p : M) ^ (r * s) ∧
    IsIntegral ℤ (π : M) ∧ IsWeilNumber (p ^ (r * s)) 1 (π : M) ∧
    ∀ v : HeightOneSpectrum (𝓞 M),
      (v.valuation M (p : M) = 1 → v.valuation M (π : M) = 1) ∧
      (v.valuation M (p : M) ≠ 1 → v.valuation M (t : M) = 1)

end Langlands.Shimura.PEL.KottwitzPointCount
