# Lifting a tail range equality

`DiscreteSeriesLeadingShuffleStatement` concerns two regular normalized
values over \(\mathbb R\) or \(\mathbb C\) with irreducible admissible
discrete-series inducing blocks. One reverses each segment in
the original fine order. The other first uses a source reordered by
\(1\oplus q\), with \(q\) acting on the fine tail positions, and has
permutation \(w(1\oplus q)\), where \(w\) is the original segment reversal.
On the leading segment both inner permutations are reversal. On the tail
they are reversal and reversal composed with \(q\), respectively.
If the corresponding regular inner values have equal ranges on the
leading segment and on the tail, the two full ranges agree as submodules
of functions on the ambient group.

The proof transports both values to the two-block refinements. Within a
refinement the inverse permutation takes a fine position to the same
outer block and applies the inverse inner permutation there. This
identifies the permuted fine target with the flattened inner targets.
The targets for the two refinements agree because the tail reordering
cancels its inverse. The range comparison then follows from
`DiscreteSeriesSpectatorShuffleFor` at the common outer parameter zero.

This is the lift needed in the reduction to the remaining segments in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques
de l'École Normale Supérieure 22 (1989), Lemma I.8(ii), printed p. 635 at (1)–(2).
