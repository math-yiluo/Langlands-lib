# Two unlinked Speh blocks over a p-adic field

`Langlands.NormalizedIntertwining.unlinkedSpehPair` proves
`UnlinkedSpehPairStatement`, the p-adic case of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.6.3, Lemma (ii), pp. 622–624.
For an unlinked pair, the induced representation is irreducible and the
normalized block exchange is holomorphic both at the given parameter and
at the permuted parameter for the reversed pair.

The proof supplies the four arguments of `unlinkedSpehPairReduction`.
For each ordering, `spehPairDominationHolomorphy` gives holomorphy directly
if either domination inequality holds. Otherwise, `discretePairPoles`
shows that a pole of a rank-one factor would force the twist, integrality
and endpoint conditions for linkage. This contradicts the hypothesis, so
`spehPairRankOneHolomorphy` gives holomorphy of the block exchange.

The reduction identifies the reversed pair with the permuted blocks and
parameters. It then applies `SpehPairAssembly.spehPairIrreducibilityCriterion`
to the two holomorphy conclusions to obtain irreducibility.
