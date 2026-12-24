# Ordering the opposite induction

`InitialSortingStatement` reduces the ordered induction needed for AGIKMS Lemma 7.2.2(2) (pp. 122–124) in §7.3 to an unsorted embedding and local presentations for adjacent GL blocks. It separates the comparison of parabolic models from the representation-theoretic interchange of segments.

Let $M$ be the smaller positive multisegment, all of whose segments start at zero. `Raw` supplies an insertion as in `InitialLanglands.Insert`, an enumeration of the resulting opposite multisegment, a finite-length admissible unitarizable residual representation $Y$ with the specified multiplicities at its index, and an embedding into the induction in that enumeration. It also supplies `Pairs` for this multisegment and $Y$.

For each enumeration and each strict adjacent inversion in doubled midpoint, `Pairs` identifies the inductions before and after permuting the pair with the images of two GL products under the same outer functor. `Pair` specifies the GL segment heads and matches the lengths and centers of the affected segments. The presentations relate each induction to its own product. Interchanging the two products requires an additional argument involving linkage.

Under `InitialOrderingStatement`, the conclusion gives `InitialPacking.Ordered`, a finite separating family of maps into monotone opposite inductions with residual classes in the prescribed support. This is a conditional reduction. The construction of the unsorted embedding and the parabolic identifications remains an input.
