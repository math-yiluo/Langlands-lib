import Mathlib.RingTheory.Discriminant
import Mathlib.LinearAlgebra.StdBasis

/-! # Trace discriminant of a finite product -/

namespace Langlands.CommutativeAlgebra

universe u v w z

/-- The trace discriminant on the basis supported in single factors is the product
of the component trace discriminants. -/
def ProductDiscriminantStatement : Prop :=
  ∀ (R : Type u) [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : ι → Type w} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {κ : ι → Type z} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) R (A i)),
      Algebra.discr R (Pi.basis b) = ∏ i, Algebra.discr R (b i)

end Langlands.CommutativeAlgebra
