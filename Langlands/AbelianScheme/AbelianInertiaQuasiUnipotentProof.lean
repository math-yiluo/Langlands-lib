import Langlands.AbelianScheme.AbelianInertiaArithmeticReduction
import Langlands.AlgebraicGeometry.FiniteEtale.KummerFactorizationProof
import Langlands.AlgebraicGeometry.FiniteEtale.TameConjugationProof
import Langlands.CommutativeAlgebra.ArithmeticRegularLocalApproximationProof

/-! # Grothendieck's monodromy theorem on the rational Tate module -/

universe u

namespace Langlands.AbelianScheme

/-- Over the fraction field of a strictly Henselian discrete valuation ring, each element of
the pointed finite étale fundamental group acts quasi-unipotently on the rational `ℓ`-adic
Tate module of an abelian variety, for a prime `ℓ` invertible in the ring. -/
theorem abelianInertiaQuasiUnipotent : AbelianInertiaQuasiUnipotentStatement.{u} :=
  abelianInertiaQuasiUnipotent_of_arithmetic
    CommutativeAlgebra.arithmeticRegularLocalApproximation
    AlgebraicGeometry.FiniteEtale.strictlyHenselianKummerFactorization
    AlgebraicGeometry.FiniteEtale.regularDivisorTameConjugation

end Langlands.AbelianScheme
