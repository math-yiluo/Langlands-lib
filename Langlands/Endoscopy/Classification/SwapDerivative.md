# Transport of a tempered derivative across the parameter swap

In the co-tempered comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §5.4, the packet on
the tempered side is read through an exchange of the two special linear
factors. This module explains how to use the shortening rule of Theorem
C.4.3 (Appendix C.4, pp. 174–175) on such a packet. The calculation is
internal to the packet-table model.

`Swap.originalLabel` identifies irreducibles using the equality of the two
groups. The transported packet has the original occurrence type. Pulling its
pairing back through a component isomorphism preserves injectivity and
bijectivity, and the label equivalence preserves multiplicity freedom.

`Swap.Blocks` specifies how the good occurrences correspond under one swap.
The bijection respects isomorphism, dimension and the image of each component
generator. Given this data at both ends of a tempered shortening, `Blocks.row`
conjugates the inclusion of surviving occurrences by the two bijections.
The induced component maps commute. For a surviving generator the two routes
both give the generator of its preimage. For a deleted generator both give
zero. `Blocks.square` lifts a quotient element to a vector over $\mathbf F_2$
and expands that vector in the coordinate basis to extend the computation to
the entire quotient.

`Blocks.top` evaluates the original weighted identity at the transported
component and the original label of each output. The source coefficients
agree by the label identification. The component square and injectivity of
the label identification give the equality of the output sums. This works
at arbitrary order. `Swap.rank` transports support by surjectivity of the
output label equivalence.

For a change of a single block, `AubertFamily.Entry.Change.derivativeOfSwap`
combines the order-one instance with `power_nonzero_iff`. The hypothesis
`CanShorten` includes the positive sign condition for deletion at length two.
The hypotheses still include the tempered top derivative, its support and
rank drop, and compatibility of the block labels and inclusion with the
specified change. The construction gives the derivative for the transported
old packets. It does not identify the new packets under Aubert duality.
