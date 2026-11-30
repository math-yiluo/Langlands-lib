import Langlands.Representation.Exponents.MaximalLeviBlockProjectionStatement
import Langlands.Representation.Exponents.MaximalLeviBlockProjectionReduction
import Langlands.Representation.Exponents.MaximalLeviBlockStatementsProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof

/-!
# Renard VII.1.3, Corollary (ii)–(iii) for the functor `r_D`

`maximalLeviBlockProjectionEquivalence` proves `MaximalLeviBlockProjectionEquivalenceStatement`:
for a maximal proper rational parabolic `P = MN` of a connected reductive group `G` over a
nonarchimedean local field and a non-self-associate irreducible supercuspidal `ρ` of `M(F)`,
the projection of the smooth representations of `M(F)` onto the block of `ρ` exists, and
`r_D` (the normalized Jacquet functor followed by that projection) is faithful on the block
of `G(F)`, has invertible unit `π → i_P^G r_D(π)`, and is an equivalence with inverse `i_P^G`.

The proof applies the reduction `maximalLeviBlockProjectionEquivalence_of_decomposition_of_blocks`
to the proofs `CuspidalSupport.rationalCuspidalInertiaDecomposition` (Renard VI.3.3.1) and
`maximalLeviBlockStatements` (Renard VII.1.3, Corollary (i)–(iii)).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VII.1.3, Corollary (ii)–(iii) for the functor `r_D`: the inclusion of the block
`M(M)_D` has a left adjoint, and for every such left adjoint the functor `r_D` is faithful,
the unit `π → i_P^G r_D(π)` is an isomorphism on the block `M(G)_Ω`, and `r_D` is an
equivalence `M(G)_Ω ≌ M(M)_D` whose inverse is `i_P^G` on `M(M)_D`. -/
theorem maximalLeviBlockProjectionEquivalence :
    MaximalLeviBlockProjectionEquivalenceStatement.{u, v} :=
  maximalLeviBlockProjectionEquivalence_of_decomposition_of_blocks.{u, v}
    CuspidalSupport.rationalCuspidalInertiaDecomposition.{u, max u v}
    maximalLeviBlockStatements.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
