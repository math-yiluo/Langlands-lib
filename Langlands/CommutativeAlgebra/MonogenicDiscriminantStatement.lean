import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # The polynomial discriminant as a trace discriminant -/

namespace Langlands.CommutativeAlgebra

universe u v

/-- Discriminant comparison for a monic polynomial separable over the fraction field,
including reducible polynomials. -/
def MonogenicDiscriminantStatement : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] (P : Polynomial R) (hm : P.Monic), 0 < P.natDegree →
      (P.map (algebraMap R K)).Separable →
      Algebra.discr R (AdjoinRoot.powerBasis' hm).basis = P.discr

end Langlands.CommutativeAlgebra
