# A single cut in the top degree for uniform cuspidal support

Let \(Z\) be a GL cut complex for \(\mathrm{GL}_n\) with \(n>0\). Suppose
`Z.Supported B`, so the representation of \(Z\) is a subquotient of
normalized induction from a finite-length quasicuspidal representation
of the Levi of \(B\). Suppose also that all sizes in \(B\) are equal.
`GLComplex.insertTerm_surjective_of_uniform` says that insertion at
`B.cuts` is onto the degree \(\operatorname{length}(B)-1\) of this complex.
This is an application of the geometric Jacquet vanishing theorem to
cuts with the same number of blocks as the support.

## Comparing the shapes

Write \(C\) for another shape with the same number of blocks. Suppose a
permutation \(w\) takes the Levi of \(B\) into that of \(C\) by conjugation.
The block-index lemma from `JacquetBlockBound` implies that the target
block of \(w x\) depends only on the source block of \(x\). The resulting
map `blockMap B C w` is onto, since every target block has a coordinate
and \(w\) is onto. It is therefore bijective. Thus two coordinates are in
the same source block exactly when their images are in the same target
block. By `TotalConjugatingCount.conjugatesLevi_iff`, conjugation gives
equality of the Levis. The corresponding block sizes agree by
`TotalConjugatingCount.size_blockMap`. Since all the sizes of \(B\) are
equal, this implies \(C=B\) as ordered shapes.

## Vanishing and insertion

For a cut \(s\) in the indicated degree the shape \(C\) of \(s\) has
\(|s|+1=\operatorname{length}(B)\) blocks. If a refinement of the Levi
of \(C\) were conjugate by a permutation to the Levi of \(B\), its
inclusion in the Levi of \(C\) would give the preceding hypothesis.
It would follow that \(s\) is `B.cuts`.

For any other cut, `quasicuspidalJacquetVanishing` therefore gives a
zero Jacquet module of the inducing product at \(C\). The normalized
Jacquet functor preserves subquotients, so the same holds for the
representation of \(Z\). Induction of this zero module gives a zero
cut term, as expressed by `GLComplex.other_term_subsingleton`. Finally,
a degree vector is a dependent tuple indexed by cuts. Inserting its
coordinate at `B.cuts` recovers it there by the formula for a single
coordinate, and at every other cut by the vanishing just proved.
