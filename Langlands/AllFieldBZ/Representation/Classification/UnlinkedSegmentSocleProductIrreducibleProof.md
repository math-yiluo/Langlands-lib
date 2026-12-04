# Irreducibility of products of unlinked segment socles

`Langlands.AllFieldBZ.Classification.unlinkedSegmentSocleProductIrreducible`
proves `UnlinkedSegmentSocleProductIrreducibleStatement.{uF,uV} F T` for
every nonarchimedean local field package `F` and its topological data `T`.
The hypotheses are that each supplied block is an actual segment socle
and that each pair of segments in the ordered datum is unlinked.
Repetitions are allowed since linkage requires both failures of support
containment.

The proof uses strong induction on the rank of the general linear group.
In rank zero, `SegmentProductOrderedAssembly.finrank_zeroDatum` identifies
the dimension of the empty product as one, so the scalar representation is
irreducible. At positive rank \(n\), the datum has at least one segment.
The sum \(k\) of the cuspidal ranks is therefore positive and bounded by \(n\),
the sum of the segment degrees. Choose a continuous nontrivial unitary
additive character using `HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`.
The theorem `segmentSocleProductHighestDerivative` identifies the derivative
of order \(k\) with the actual product at rank \(n-k\) formed by removing
each segment's last member and deleting the resulting empty segments.

The private lemma `truncations_unlinked` lifts any linkage between two
surviving truncations to linkage between their original segments. It
orients the linkage as a precedence relation and applies
`precedes_of_lower_precedes` from `SegmentInitialTruncationOrder`.
The same module's `precedes_of_base_eq_last_twist` shows that no original
segment begins at the positive unit twist of another segment's last
member. These arguments use `cuspidalIntegralTwistFreeness` for the
integral twist coordinates. The induction hypothesis and the product
derivative isomorphism give irreducibility of the order-\(k\) derivative.

The theorem `nonjuxtaposedSegmentSocleDerivativeStrictMono`, applied with
`segmentSocleDerivative`, takes strict containments of invariant subspaces
to strict containments of their images under the order-\(k\) derivative.
If the original product had an invariant subspace strictly between bottom
and top, its derivative image would be strictly between the two derivative
images of those bounds. This contradicts irreducibility of the derivative.
The proof uses `segmentSocleProduct_nontrivial` from
`OrderedSegmentProductSocleProof` to obtain a nonzero product and the
general lemma `subrepresentation_nontrivial` to obtain a nontrivial
subrepresentation lattice.

The strict containment argument is the subspace form of the constituent
argument in Zelevinsky's Proposition 4.3. The actual Leibniz filtration
describes the cuspidal support of each constituent of a derivative by
choosing whether to shorten each segment. For a highest derivative of an
irreducible constituent, the support shift and the separation of endpoints
force every segment to be shortened. Thus each irreducible subquotient
survives the derivative of order \(k\), and exactness gives the strict
containments used above.

This proves the sufficient direction of Theorem 4.2, printed pp. 184–185,
including the rank-zero convention of §6.5, printed p. 189, in A. V.
Zelevinsky, *Induced representations of reductive p-adic groups II*
(1980). The retained source is `zelevinsky-1980-induced-ii` with SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
