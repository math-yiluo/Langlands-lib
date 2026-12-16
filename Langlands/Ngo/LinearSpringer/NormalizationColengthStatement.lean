import Langlands.Ngo.LinearSpringer.SpectralOrder
import Mathlib.RingTheory.Length

/-! # Serre's δ invariant as a length over the disc -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- For a monic `P` of positive degree with separable generic fibre, the quotient `B♭/B` of the
normalization by the spectral order has finite length over `k[[t]]`, and this length equals
Serre's invariant `δ`, the dimension of `B♭/B` over `k`. -/
def NormalizationColengthStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    IsFiniteLength (PowerSeries k) (normalizationQuotient P hP) ∧
      Module.length (PowerSeries k) (normalizationQuotient P hP) = (delta P hP : ℕ∞)

end Langlands.Ngo.LinearSpringer
