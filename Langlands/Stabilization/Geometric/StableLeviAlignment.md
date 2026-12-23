# Comparing two presentations of a stable Levi coefficient

In Arthur, *A stable trace formula I. General expansions*, §10, pp. 139–140,
the same enlarged stable Levi coefficient occurs in a term on the Levi
side and in terms indexed by extensions of its endoscopic datum. The
following criterion for equality is derived from §7, (7.3)–(7.4), p. 94,
by inversion. It concerns compatible choices of bases, measures and
auxiliaries at the same set of places.

`StableLeviLabel.Changes` specifies a relation on presentations of stable
admissible elliptic labels and an `Alignment` for every related pair.
The ordinary indices in the two parts correspond with equal invariant
coefficients and equal inverse transfer entries at the selected labels.
The proper fibres also correspond. A pair is `Relevant` if it maps to
the selected coordinate and is elliptic and admissible. The correspondence
preserves relevance and, for relevant pairs, the endoscopic weight and
the relation on the smaller labels. `CoefficientCase.LowerFamilies`
gives elliptic support and the actual smaller families with the `Uses`
identity, including its extension by zero.

`StableLeviLabel.coeff_eq` writes the coefficient as a difference of two
sums by `CoefficientRecursionStatement`. The two supports are bounded by
those of the ordinary input and of `lowerFibre`, respectively. The
Kronecker factor and elliptic support give `properTerm_zero` outside the
relevant pairs. For each relevant pair `properTerm_eq` identifies its term
with the weight times the coefficient at `child`. Now `Changes.coeff_eq`
reindexes both sums and proves equality on the children by induction on
the global rank of the **first** presentation. It uses no equality of
stable coefficients as an input to the alignment. Constructing changes
of presentation from group isomorphisms and comparing their ordinary
inputs are separate geometric questions.
