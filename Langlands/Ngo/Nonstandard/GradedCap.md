# Monodromy on the columns of a support row

In Proposition 7.7.4 of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, the graded local system on the larger open has a semisimple piece
for each perverse degree. This module gives the corresponding direct
sum construction for an arbitrary family of representations $D_k$ over
a field $F$, indexed by the integers.

`rowColumn ρ k` is the image of the canonical injection of $D_k$ into
$\bigoplus_j D_j$. The direct sum action preserves this image since it
acts on each summand by the supplied representation. `rowDecomposition`
gives the internal decomposition of the sum into these images. Its
inverse to the summation map is induced by the injections with codomain
restricted to their ranges. Both identities are checked on single
summands. `rowColumn_semisimple` uses the equivariant surjection onto
the image to carry semisimplicity from $D_k$ to this subrepresentation.

`HasCapTransport.free_of_columns` applies the [monodromy transfer
lemma](CapTransport.md) to this decomposition. The degree condition on
an exterior generator needs to be checked only on the injection of each
$D_k$, where the image has to lie in the injection of $D_{k-1}$. This
matches the degree condition `RowLowering` on a geometric support row.
The hypotheses on freeness at the larger support, equivariance, the
locally fixed split inclusion, and transport of endomorphisms are retained.
