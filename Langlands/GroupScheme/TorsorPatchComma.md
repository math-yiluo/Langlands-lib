# Patching as a comma category

Let $K\to U$ and $K\to D$ be arrows of schemes over $S$. For a group
scheme $G$ over $S$, `Patch.toComma` identifies the patch groupoid with
the comma category of the two reindexing functors to the torsor fibre
on $K$. The overlap arrow goes from the restriction from $U$ to the
restriction from $D$. It is invertible because the fibre is a groupoid.

For a $G$-scheme $Z$, `SectionPatch.toComma` gives the analogous
equivalence for the quotient fibres. Its object map `commaObj` regards
the two sections as parts of the two quotient objects. Applying
`QuotientObject.restrict_fst` to both sections identifies the matching
equation with the hypothesis of `QuotientObject.homMk`. The overlap
arrow therefore preserves the sections. Conversely, `ofCommaObj`
projects this compatibility to $Z$ and recovers the matching equation.

These comparisons follow from the definitions in `TorsorPatch`,
`TorsorQuotientPatch` and `TorsorQuotientRestriction`. In each case the
two components determine a morphism. For pairs, preservation of both
sections is exactly the precomposition equation for a morphism of
section patches. This gives full faithfulness. Reassembling the fields
of each comma object gives essential surjectivity.
