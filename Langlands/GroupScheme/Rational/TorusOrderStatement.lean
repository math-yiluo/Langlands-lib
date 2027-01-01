import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Torus.LatticeGalois
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Determinant

/-! # Rational points of a torus over a finite field -/

open AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

/-- If a commutative group scheme over a finite field splits as a torus over
`K`, its order is the absolute determinant of `q − F` on the character lattice
there. Here `F` acts by arithmetic Frobenius on the coefficients. -/
def TorusOrderStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K]
    (T : CommGroupScheme (Spec (CommRingCat.of k))),
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k K)).obj T.toGrp) →
      Nat.card (rationalPoints T.toGrp) =
        (LinearMap.det (Fintype.card k • LinearMap.id -
          characterLattice.galoisRepresentation k K T
            (FiniteField.frobeniusAlgEquivOfAlgebraic k K))).natAbs

end Langlands.GroupScheme
