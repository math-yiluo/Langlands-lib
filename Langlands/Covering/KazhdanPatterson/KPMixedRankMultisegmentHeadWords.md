# Recognition of Langlands words at arbitrary cuspidal ranks

`KPMultisegmentOrdering.headCuspidalWord` lists the weak classes of the
irreducible segment members on the cuspidal shape. The members of each
segment occur in decreasing order, and the segments follow the given
enumeration. `headCuspidalWord_eq_flatten` identifies this list with the
concatenation of `headSegmentWords` by using the equivalence between the
positions in the flattened shape and the positions within its blocks.

`headSegmentWords_interleave_of_common_subrepresentation` compares two
products of segment heads of the same positive rank when a genuine
irreducible representation embeds into both. It assumes
`KPHeadIsReversedSocle`, the tensor-factor property, the skew-symmetry
and radical identities for the pairing, the diagonal pairing identity,
and comparison data with trivial cochains for positive-rank block shapes.
The concatenation of the first product's decreasing segment words
interleaves the second product's decreasing segment words.

The proof embeds each product into the cuspidal induction of its
decreasing member families. The common subrepresentation produces a
conjugate Jacquet quotient of the second product's inducing tensor.
Applying the weak cuspidal rank formula to each reversed segment
recovers the refinement in that quotient. The head Jacquet word
formula identifies the letters, and minimality of the geometric lemma
representative preserves their order within each segment block.

The decreasing member families come from Kaplan–Lapid–Zou,
Proposition 7.2. The interleaving is the Jacquet comparison used for
uniqueness in Theorem 7.5, whose proof refers to the geometric lemma
comparison in Mínguez–Sécherre, §§5.5–5.6.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659), [Mínguez–Sécherre](https://doi.org/10.1112/S0010437X12000590)
