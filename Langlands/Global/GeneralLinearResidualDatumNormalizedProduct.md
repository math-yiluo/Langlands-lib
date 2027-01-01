# Evaluating a normalized block swap by regular local presentations

The product formula `blockSwapGlobalNormalizedValue` uses a finite sum of
transported tensors, multiplied by the scalar factors of the integral and
divided by the product of the local denominators. A denominator in this
formula can vanish at the point of interest. The following results specify
which **value** to use in that case.

## Change of presentations

Write \(B(Q,P;s)\) for this product with finite presentations \(Q\) and
infinite presentations \(P\), keeping the measures, scalar multipliers,
point and section coefficients fixed. Suppose the original presentations
are simultaneously regular at some parameter \(w\). For a second system
\((Q',P')\) regular at \(z\),
`tendsto_blockSwapGlobalNormalizedValue_of_regular` gives
\[
  \lim_{s\to z,\ s\ne z} B(Q,P;s)=B(Q',P';z).
\]
Here both finite systems present the same normalized operators. The
archimedean numerators and denominators obey the cross multiplication
identity. The theorem assumes irreducibility and admissibility of the finite
components on the chosen finite set and admissibility of the permuted
archimedean blocks.

The proof uses `meromorphic_blockSwapGlobalNormalizedValue` for continuity
of the replacement at \(z\). The original denominator is entire and nonzero
at \(w\). The identity theorem rules out a zero germ at \(z\), so the
denominator is nonzero on some punctured neighborhood. The replacement
denominator is nonzero near \(z\) by continuity. On their common domain,
`blockSwapGlobalNormalizedValue_eq_of_cross` identifies the products.

`IsRegularSwapSystem` records a specified system of normalized
presentations and their regularity at the parameters above \(z\). The
finite presentations use the supplied additive characters and self-dual
measures at the places of \(S\), with the balanced two-block parameter.
The infinite ones use the standard parameter systems and the supplied
units, with `placeParameter r t z`. This is the witness data in
`IsBlockSwapLocalNormalizedHolomorphicAt`, retained so that the same
presentations can also be used to evaluate the product.

For standard blocks of cuspidal data trivial on the split centres,
`exists_regular_blockSwapGlobalNormalizedValue` constructs such a
replacement at every specified \(z\) with \(\Re z\ge 0\), assuming
irreducible admissible components and original normalized presentations
regular together somewhere. It applies
`isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg` with
`blockSwapLocalHolomorphyInputs`. Equality of the archimedean normalizing
factors gives the cross multiplication identity. The choices work uniformly
in the evaluation point, measures, multipliers and finite sums of tensors.

## Connection with the self-pair normalization

In equal ranks, take swapped presentations on the dual side, the standard
additive character, archimedean units one, and a finite set outside which
the factor choice is unramified. Suppose the standard completed
normalization of a continuation of the integral agrees meromorphically
with \(cG\), using the indicated place parameters and completed L-function.
If \(G\) tends to \(x\) through nonzero arguments at zero,
`isNormalizedSwapLimit_of_standardProduct` gives `IsNormalizedSwapLimit`
with value \(cx\). The proof uses `completedPairEpsilonProduct_blockSwap_eq`
to identify the two epsilon factors, then takes the punctured limit.
In particular, for \(G=B(Q,P;\cdot)\) as above one may take
\(x=B(Q',P';0)\). This calculation keeps the factor \(c\) and does not
identify the resulting value with the original section.
