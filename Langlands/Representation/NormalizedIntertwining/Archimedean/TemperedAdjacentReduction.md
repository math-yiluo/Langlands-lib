# Closed-cone holomorphy from adjacent transpositions

The module gives a conditional reduction for the holomorphy assertion in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (2), p. 608.
Its inputs are holomorphy for a single adjacent swap on the closed half-plane
and preservation of holomorphy under length-additive composition.

`normalizedHolomorphicOnReorderings_of_adjacent` takes these two inputs for
the reorderings of a fixed tempered family. The induction peels off a single
swap, so the family for the next step is still a reordering of the original
one. `temperedHolomorphyOnClosedCone_of_adjacent` applies this result to each
irreducible admissible tempered family.

The proof uses the inversion-count induction of `HolomorphyOnInversions` for the
archimedean notion of a presentation. At an adjacent descent \((i,j)\) of
\(\sigma\), the transposition \(\tau=(i,j)\) has just that inversion. The
permutation \(\sigma\tau\) has fewer inversions, all of which are inversions of
\(\sigma\) after transport by \(\tau^{-1}\). The original closed-cone
inequalities thus give the adjacent hypothesis at \(s\) and the induction
hypothesis at \(\tau s\). The length-additive composition hypothesis gives
holomorphy for \((\sigma\tau)\tau=\sigma\). For the identity, the block
parameters supply the normalized identity presentation.
