# Pole bounds for arbitrary cuspidal pairs

Let $T$ and $T'$ be cuspidal operator realizations over a number field,
both trivial on the split centre. The two-block section $\varphi$ induces
from $T$ and the chosen contragredient of $T'$. For each adelic point,
`blockSwapPointEstimates` proves that the ordinary block-swap integral on
the relative line admits meromorphic continuation. On $\Re z\geq 0$ its
only possible pole is simple at $z=1$, and a pole there requires
`IsBlockSwapSelfPair T T'`. This means that the ranks agree and the two
inducing realizations are equivalent. The necessary condition does not
assert a nonzero residue for a particular section or evaluation point.

`exists_blockSwapLinePoleProfile` gives the same pole bound for all linear
functionals on the span of the intertwining values sufficiently far to the
right. The half-plane defining this span can be chosen before the functional.

## Derivation

This is the two-block application of the normalization in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §III.1. The local
inputs are the p-adic `normalizedCocycle` and `temperedHolomorphy` and the
archimedean `unitaryHolomorphy`. Their conjunction proves
`blockSwapLocalHolomorphyInputs`.

Choose presentations with irreducible admissible components for both
realizations and both contragredients by
`exists_presentation_hasIrreducibleAdmissibleComponents`. Transport the
component conditions to the smooth factors and use the group algebra
criterion for simplicity. `nonempty_finitePairFactorChoice` applies to
the standard adelic additive character because it is trivial on the
diagonal. Choose rectangular Haar measures compatible with the resulting
local measures by `exists_completion_haar_heq`, and at infinity take the
real and complex self-dual measures of scale one.

Start with a finite set outside which the section is spherical, and include
the exceptional places of the presentations used in the normalization.
For the pointwise pole bound enlarge this set to include the nonintegral
places of the point. Apply
`blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside_full` with
unit scales and convert the contragredient condition by
`isBlockSwapSelfPair_iff`. The transfer to linear tests uses
`exists_finiteDimensional_blockSwapIntertwiningLineSpan` and
`blockSwapIntertwiningLinePoleProfile_of_pointwise`.

## The additional growth condition

`HasPairArchimedeanGrowth T T'` means that for some real and complex
unit scales the normalized compact evaluations satisfy
`HasStandardBlockSwapArchimedeanGrowth`. Given such scales, the second
part of `blockSwapPointEstimates` applies
`blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full` with the
same finite data. The pole bound and this quotient estimate together give
`HasPairArchimedeanGrowth.clearing` by `blockSwapPointIntegral_hasPairClearing`.
The latter uses unitarity of the two central characters, which follows from
split-centre triviality. The linear-test bound and the pointwise quotient
estimate give `HasPairArchimedeanGrowth.continuation`, the equal-rank input
for two-block packet detection. The growth condition remains a hypothesis
of these last two conclusions.
