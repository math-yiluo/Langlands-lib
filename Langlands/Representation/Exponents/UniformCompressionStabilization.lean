import Langlands.Representation.Exponents.UniformCompressionRepresentationReduction
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessProof
import Langlands.Representation.CuspidalSupport.RationalUniversalSmallProgeneratorProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingProof

/-! # Renard VI.9.1: uniform stabilization of compact compression

This module proves `UniformCompressionStabilizationStatement` (Renard 2026, VI.9.1
Proposition) for the dynamic parabolic of a cocharacter, at arbitrary independent
field and carrier universes. One exponent, chosen before the carrier and the
representation, makes the power ranges and power kernels of the compressed action
stationary, and the stable image and the kernel supremum are complementary.
-/

namespace Langlands.Aubert.General.RationalPointFamily

universe u v

/-- Renard VI.9.1 Proposition (uniform stabilization) for dynamic parabolics: the
published representation reduction applied to the five representation-theoretic
theorems (Jacquet's admissibility theorem, the cuspidal inertia product decomposition,
fixed-level finiteness of cuspidal inertia classes, the norm-kernel small progenerator
and the finite cuspidal induced embedding), each at universes `u` and `max u v`. -/
theorem uniformCompressionStabilization :
    UniformCompressionStabilizationStatement.{u, v} :=
  uniformCompressionStabilization_of_representationStatements
    CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, max u v}
    CuspidalSupport.rationalCuspidalInertiaProductDecomposition.{u, max u v}
    CuspidalSupport.rationalCuspidalInertiaFiniteness.{u, max u v}
    CuspidalSupport.rationalUniversalSmallProgenerator.{u, max u v}
    rationalCuspidalInducedEmbedding.{u, max u v}

end Langlands.Aubert.General.RationalPointFamily
