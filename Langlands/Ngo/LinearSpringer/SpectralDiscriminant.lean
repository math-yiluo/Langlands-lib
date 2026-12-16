import Langlands.Ngo.LinearSpringer.SpectralOrder
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Length
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The numerical discriminant identity on a geometric disc -/

namespace Langlands.Ngo.LinearSpringer

universe u

/-- For a generically separable spectral order of rank below the characteristic,
the order of the discriminant equals twice the colength plus the rank minus the
number of branches. -/
def SpectralDiscriminantStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p]
    (P : Polynomial (PowerSeries k)) (hm : P.Monic),
    0 < P.natDegree → P.natDegree < p → (genericPolynomial P).Separable →
    Module.Finite k (normalizationQuotient P hm) ∧
    IsFiniteLength (PowerSeries k) (normalizationQuotient P hm) ∧
    Module.length (PowerSeries k) (normalizationQuotient P hm) = ↑(delta P hm) ∧
    (↑(2 * delta P hm + (P.natDegree - Nat.card (Branch P))) : ℕ∞) = P.discr.order

end Langlands.Ngo.LinearSpringer
