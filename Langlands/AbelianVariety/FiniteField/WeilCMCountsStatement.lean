import Langlands.Shimura.Unitary.HarrisCMTypePrimes
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Prescribing CM multiplicities from the valuations of a Weil number -/

open NumberField IsDedekindDomain Langlands.Shimura

namespace Langlands.AbelianVariety

/-- Integral local multiplicities compatible with conjugation and the CM valuation formula. -/
def WeilCMCountsStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (p a : ℕ) [Fact p.Prime],
    0 < a → ∀ x : L, IsIntegral ℤ x → x * IsCMField.complexConj L x = (p : L) ^ a →
    (∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal → a ∣ w.asIdeal.inertiaDeg ℤ) →
    ∃ n : HeightOneSpectrum (𝓞 L) → ℕ,
      ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
        n w + n (conjPrime w) = w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ∧
        ∀ (b : ℕ) (y : L),
          (w.valuation L y) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
            (w.valuation L ((p : L) ^ b)) ^ n w →
          (w.valuation L x) ^ b = (w.valuation L y) ^ a

end Langlands.AbelianVariety
