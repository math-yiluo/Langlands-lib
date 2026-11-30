import Langlands.Representation.CuspidalSupport.BernsteinBlockCharacterizationStatementInputs
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockJacquetFaithfulProof
import Langlands.Representation.CuspidalSupport.RationalSummandSmallProgeneratorProof

/-! # Renard VI.7.2, Proposition: characterizations of a Bernstein block

For an actual standard cuspidal datum `(M, ρ)` of a standard family, a smooth representation `V`
lies in the Bernstein block of `(M, ρ)` if and only if it embeds in a direct sum of
`i_P^G(τ_k)` with every `τ_k` in the inertia block of `ρ`, if and only if it is a subquotient of
such a sum, if and only if no cuspidal datum `(L, σ)` not inertially equivalent to `(M, ρ)` has
`σ` as a subquotient of `r_Q^G(V)`.

The proof applies the published reduction `bernsteinBlockCharacterization_of_statements` to the
published proofs of its five inputs: Renard VI.3.3.1 (`rationalCuspidalInertiaDecomposition`),
VI.3.5 (`rationalWholeCuspidalCategoryDecomposition`), VI.5.2 for represented parabolics
(`RepresentedParabolic.leviInductionNoSupercuspidalSubquotient`), VI.10.3
(`bernsteinBlockJacquetFaithful`) and VI.4.1 (`rationalSummandSmallProgenerator`). -/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.2, Proposition: for the actual standard cuspidal data of a standard family, a
smooth representation (carriers in `max uF uV`) lies in the saturated Bernstein block of the class
of a datum `(M, ρ)` iff (i) it embeds in a direct sum of normalized inductions `i_P^G(τ_k)` with
every `τ_k` in the inertia block of `ρ`, iff (ii) it is a subquotient of such a sum, iff (iii) for
every cuspidal datum `(L, σ)` not inertially related to `(M, ρ)`, `σ` is not a subquotient of the
normalized Jacquet module `r_Q^G(V)` along the standard parabolic of `(L, σ)`. -/
theorem bernsteinBlockCharacterization : BernsteinBlockCharacterizationStatement.{uF, uV} :=
  bernsteinBlockCharacterization_of_statements.{uF, uV}
    rationalCuspidalInertiaDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}
    Aubert.General.RepresentedParabolic.leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
    bernsteinBlockJacquetFaithful.{uF, uV}
    rationalSummandSmallProgenerator.{uF, max uF uV}

end Langlands.CuspidalSupport
