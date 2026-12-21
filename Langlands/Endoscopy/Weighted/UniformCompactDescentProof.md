# Proof of the ambient rank bound and its use in descent

The proof of `uniformCompactDescent` applies the regular comparison to
each common index of [compact Lie descent](CompactLieDescent.md).

## Ranks

The perfect pairing identifies $X$ with the dual of $Y$. Choosing a basis
of $Y$ and its dual therefore gives equality of their integral ranks.
For the first cover $A$, the injection `coroots.e₁` and the surjection
`Mε.placement.characters` give

$$
\operatorname{rank}Y_A\leq\operatorname{rank}Y_{M_\epsilon}
\leq\operatorname{rank}Y_D.
$$

For the second cover $B$, the pullback by $\psi$ identifies the rational
character spaces of $B$ and $A$. Extension of scalars preserves rank.
This proves `CompactLieData.pair_ranks` for the whole index set.

## The two regular values

The bound on $p$ gives Waldspurger's root tests through `rootPrimeTests_of_lt`.
In `CompactLieData.LaurentAt.regular_of_rank` these tests give
coprimality of the two Weyl orders to $p$. Apply
`StableLieFamily.ModelInputs.exists_family` on the prescribed diagrams
over the Laurent series field, using the separate test on the order of
$\Gamma$. Transport Levi directions from the first side to the second.

Apply `rankUniformTransfer` with the given field first and the Laurent
series field second. In the latter field use the paired reduction measures
on the two newly constructed families. Changing measures preserves their
unramified property and both diagrams. Hence the assumed integral identity
applies to these two families with these measures. `PairedLocalIdentity.regular`
extends it to every regular argument by toral integrality.

The graph on the given field is the prescribed graph by `PairedAt.graph`.
For each argument $q$ lift its joint label to a single Laurent series
argument $z$. The two reduced values at $q,jq$ equal the corresponding
values at $z,j'z$ by the individual facet comparison on both sides. The
assumed `WeightedFacetIndependenceStatement` is used here for both members
of the pair, which lie in the same universes.
`PairedRescaling` expresses the original values at $q,jq$ by multiplying
these reduced values by the same factor. This needs the original paired
measures only if $q$ is integral. Commuting that factor with the fixed
coefficient gives the desired equation. `LieEvaluation.PresentsLocal.value_eq`
identifies the stable values with the two covered evaluations.

## Summation

The equations for all common indices give `P.nonstandard`. Apply
`descentProjection` and `inducedPairs` as in
[LaurentCompactDescentProof](LaurentCompactDescentProof.md). They supply
the projected correspondence, the fixed center diagrams with the corrected
ratios and the equality of the sums. Under the standard comparison,
`P.ordinary_eq` and `P.innerValues.sum_eq` identify the outer terms.
