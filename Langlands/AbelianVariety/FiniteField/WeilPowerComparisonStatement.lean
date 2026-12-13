import Langlands.AbelianVariety.FiniteField.HondaTateStatement
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Comparing Weil numbers by their valuations -/

open NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

/-- The nonarchimedean comparison over `p` suffices to identify suitable powers. -/
def WeilPowerComparisonStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (σ : L →+* ℂ)
    (p a b : ℕ) [Fact p.Prime] (x y : L),
    IsWeilQNumber (p ^ a) (σ x) → IsWeilQNumber (p ^ b) (σ y) →
    (∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      (w.valuation L x) ^ b = (w.valuation L y) ^ a) →
    ∃ d : ℕ, 0 < d ∧ x ^ (b * d) = y ^ (a * d)

end Langlands.AbelianVariety
