import Langlands.Representation.Families.InducedTwistsUniformDetectionFromInputsProof
import Langlands.Representation.Jacquet.StandardFixedVectorSubquotientGenerationProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Uniform compact-open detection for induced unramified twists: proof

Renard 2026, proof of the VI.8.4 Proposition, first paragraph of printed p.193 / PDF
p.199: for an irreducible smooth representation `ρ` of the Levi points `M(k)` of an
actual rational parabolic `P = MU`, one compact open subgroup `K` of `G(k)` has nonzero
fixed vectors in every irreducible subquotient of every induced unramified twist
`i_P^G(ρ ⊗ ψ)`.

The proof applies `inducedTwistsUniformDetectionFromInputs` to the published proofs of its
three premises: the VI.9.4 Corollary, VI.9.6.1 second adjointness and the V.5.1–V.5.2
joint special-compact basis.
-/

universe u v

namespace Langlands.Renard.AlgebraicFamily

/-- Uniform detection used in the proof of Renard VI.8.4: for every irreducible smooth
representation `ρ` of the Levi points of an actual rational parabolic `P = MU`, one compact
open subgroup `K` of `G(k)` has a nonzero fixed vector in every irreducible actual
subquotient of `i_P^G(ρ ⊗ ψ)`, for every unramified character `ψ` of `M(k)`. -/
theorem inducedTwistsUniformDetection : InducedTwistsUniformDetectionStatement.{u, v} :=
  inducedTwistsUniformDetectionFromInputs.{u, v}
    Langlands.Jacquet.standardFixedVectorSubquotientGeneration.{u, max u v}
    Langlands.Aubert.General.RepresentedParabolic.leviSecondAdjointness.{u, v}
    Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}

end Langlands.Renard.AlgebraicFamily
