# Joint pairing for the corrected twisted factors

In `TwistedAssemblyStatement` the factor laws and the raw factor comparison concern geometric data with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The construction for abstract relative terms in the first clause is independent of this input.

`TwistedAssemblyStatement` relates two descriptions of the factor in
nonarchimedean twisted matching. `TwistedTransferFactor.RelativeTerms`
separates the splitting term from the relative third term.
`SimultaneousTransfer.Bifactor` takes one root product at each match and
one joint pairing for each ordered pair of matches.

## Relative formulas

Let $i$ be the ratio of the splitting values at two matches, $r$ the ratio
of the root products, and $c$ the third term given by the pairing of the two
cycles. The formulas of `TwistedTransferFactor.Absolute` are

$$
\Delta'_{\rm rel}=r(ic)^{-1},\qquad
\Delta_{D,\rm rel}=r^{-1}ic.
$$

These are the ratios before restoring the discriminant. The first assertion
states that for either convention there exists a `Bifactor` whose relative
value is exactly this ratio. `conventionRoots` preserves the root orbits and
their arguments. It keeps each character for the prime convention and
inverts each character for the renormalized convention. The remaining
factor can be obtained by combining the cycle pairing with the Tate pairings
of the two splitting classes. The assertion only specifies the required
root data and relative values, leaving the joint complex nonunique.

## Absolute factors and matching

Assume `TwistedTransferFactor.RawStatement`,
`TwistedTransferFactor.FactorLawsStatement` and
`Transfer.TwistedNormalizationStatement`. Take a geometric datum with terms
satisfying `AlongOrbits` for a family of source data satisfying `Normalized`.
Fix the source and stable spaces with the characters prescribed by the
convention. Then there is a single such `Bifactor` for which

* transitivity of the input cycle contribution is equivalent to the existence
  of `SimultaneousTransfer.Factors` with this relative datum,
* the solutions of `IsRaw` are exactly the `Transfer.rawFactor` coefficients
  of those `Factors`, with the same matching equation for every pair of tests.

This applies to any normalization scalar and also to an empty matching locus.
All geometric and orbit data are inputs. The comparison makes no claim that
an arbitrary relative product has the orbit properties or that solutions of
the matching equation exist for all source tests.
