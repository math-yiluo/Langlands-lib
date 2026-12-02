import Langlands.Representation.LanglandsClassification.LanglandsClassificationFromInputsProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Exponents.LeviJacquetFiniteLengthProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof

/-! # The Langlands classification (Renard VII.4.2): proof

Renard 2026, VII.4.2, Theorem (printed p.243 / PDF p.249, proof to printed p.246 / PDF
p.252). For a Langlands triplet `(P = MN, σ, ψ)` the normalized induced representation
`i_P^G(σ ⊗ ψ)` has a unique irreducible quotient; two triplets with a common irreducible
quotient have the same standard Levi, unramified characters with the same real part and
isomorphic twists `σ ⊗ ψ`; and every irreducible smooth representation of `G(F)` is a
Langlands quotient.

The proof applies the conditional reduction `langlandsClassificationFromInputs` to the
proofs of its four premises: second adjointness (VI.9.6), finite length of normalized
induction (VI.6.2), admissibility of irreducible smooth representations (VI.2.2) and finite
length of normalized Jacquet modules (VI.6.4).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VII.4.2, Theorem: parts (i), (ii) and (iii) of the Langlands classification for
Langlands triplets of a connected reductive group over a nonarchimedean local field, for
fields in universe `u` and representation carriers in universe `v`. -/
theorem langlandsClassification : LanglandsClassificationStatement.{u, v} :=
  langlandsClassificationFromInputs.{u, v}
    leviSecondAdjointness.{u, v}
    leviInductionFiniteLength.{u, v}
    Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, v}
    leviJacquetFiniteLength.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
