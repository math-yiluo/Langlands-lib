import Langlands.Representation.Families.InducedIrreducibilityOpenAssembly
import Langlands.Representation.Families.InducedTwistsDetectionReduction
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof
import Langlands.Representation.Jacquet.StandardFixedVectorSubquotientGenerationProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Renard VI.8.4 Proposition: proof

Renard 2026, VI.8.4 "Utilisation de la platitude", Proposition (printed pp.192–193 /
PDF pp.198–199): if `i_P^G(ρ ⊗ ψ₀)` is irreducible, it stays irreducible for `ψ` in a
principal Zariski open subset of `X(M)` containing `ψ₀`. The proof applies the
assembly `InducedIrreducibilityOpenAssembly.inducedIrreducibilityOpen_of_statements`
to the proofs of its three inputs; the third, uniform detection of the induced twists,
is the reduction `inducedTwistsUniformDetection_of_inputs` applied to the proofs of its
own three inputs.
-/

universe u v

namespace Langlands.Renard.AlgebraicFamily

open Langlands.Aubert.General.RepresentedParabolic

/-- **Renard VI.8.4 Proposition**: for an actual rational parabolic `P = MU` of a
connected reductive `G`, an irreducible smooth `ρ` of `M(F)` and an unramified `ψ₀`
with `i_P^G(ρ ⊗ ψ₀)` irreducible, there is a polynomial `f` in the canonical
coordinates of `X(M)` whose principal open set contains `ψ₀` and on which every
`i_P^G(ρ ⊗ ψ)` is irreducible. -/
theorem inducedIrreducibilityOpen : InducedIrreducibilityOpenStatement.{u, v} :=
  InducedIrreducibilityOpenAssembly.inducedIrreducibilityOpen_of_statements
    CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, v}
    arbitraryParabolicQuotientCompact.{u}
    (inducedTwistsUniformDetection_of_inputs
      Jacquet.standardFixedVectorSubquotientGeneration.{u, max u v}
      leviSecondAdjointness.{u, v}
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u})

end Langlands.Renard.AlgebraicFamily
