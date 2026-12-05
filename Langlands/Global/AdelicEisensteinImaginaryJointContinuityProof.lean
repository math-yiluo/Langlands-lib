import Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof

/-! # Joint continuity of Eisenstein series on the imaginary axis

Bernstein–Lapid 2024, Theorem 2.3 (1) in the Fréchet form of the Corollary of §8.6, and
Lapid 2011, Proposition 6: a pointwise continuation of the Eisenstein series `E(φ, λ)` of
`φ ∈ A^2_P`, holomorphic on a domain containing the imaginary parameters, is jointly continuous
in `(λ, g) ∈ i𝔞_P^* × G(𝔸)`. This file proves the Library statement
`EisensteinImaginaryJointContinuityStatement`. -/

namespace Langlands.Global

/-- **Joint continuity of Eisenstein series on the imaginary axis**: a proof of
`EisensteinImaginaryJointContinuityStatement`.

`eisensteinImaginaryJointContinuityReduction` derives the statement from the root-hyperplane
form `EisensteinJointRootHyperplaneStatement.{0}` by Cauchy's integral formula in a direction
transversal to the root hyperplanes, and `eisensteinJointRootHyperplane` proves that form. -/
theorem eisensteinImaginaryJointContinuity : EisensteinImaginaryJointContinuityStatement :=
  eisensteinImaginaryJointContinuityReduction eisensteinJointRootHyperplane

end Langlands.Global
