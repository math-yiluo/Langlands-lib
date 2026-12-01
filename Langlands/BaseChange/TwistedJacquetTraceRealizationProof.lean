import Langlands.BaseChange.TwistedJacquetTraceMatrix
import Langlands.Representation.Exponents.UniformCompressionRepresentationReduction
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessProof
import Langlands.Representation.CuspidalSupport.RationalUniversalSmallProgeneratorProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingProof

/-! # Twisted Jacquet trace realization for `GL_n` over a finite extension -/

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily

universe u v z

/-- Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988),
Proposition 7.1: one ambient test on `GL_n(E)` realizes a given Levi test on the
unnormalized Jacquet modules of all irreducible admissible twisted pairs. The
uniform stabilization of compressions follows from the five representation
statements of Renard VI, all proved in the Library. -/
theorem twistedJacquetTraceRealization :
    TwistedJacquetTraceRealizationStatement.{u, v, z} :=
  twistedJacquetTraceRealization_of_uniformCompression
    (uniformCompressionStabilization_of_representationStatements
      CuspidalSupport.rationalPointsIrreducibleAdmissible
      CuspidalSupport.rationalCuspidalInertiaProductDecomposition
      CuspidalSupport.rationalCuspidalInertiaFiniteness
      CuspidalSupport.rationalUniversalSmallProgenerator
      rationalCuspidalInducedEmbedding)

end Langlands.BaseChange
