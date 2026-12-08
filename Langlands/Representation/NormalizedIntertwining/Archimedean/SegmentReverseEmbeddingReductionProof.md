# Reduction of the reverse segment embedding by Hermitian transposition

The proof follows the dualization in §I.9, p. 638, of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (1989).

`segmentDiagram_surjection` specializes `DiscreteSeriesSegmentDiagramFor`
to zero segment twists and the identity permutation in the restriction.
The map at the sorted parameter and the diagram's injection of the
segment product have matching images as functions on the ambient group.
The proof retargets the first map to the codomain of the injection and
composes it with the inverse of the injection onto its range. This
preserves the compact and Lie algebra actions and gives a surjection
onto the segment product.

`reverseEmbedding_of_inputs` takes a construction of a reflected quotient
with starting point \(-x_i-k_i\) from a given quotient with starting
point \(x_i\). The general segment quotient existence premise supplies
such a construction by specializing it to the reflected starting point.
The proof sorts the reflected data by total reversal followed
by the given sorting permutation and reversal inside each segment.
Within a segment the old and new positions sum to \(k_i\), and the
reflected exponent at the new position is the negative of the old
exponent. Thus the sorted reflected list is decreasing, and the bound
on the original centers implies the diagram inequality for the
reflected centers. The proof transports the resulting surjection along
the equalities of the ordered block shapes, block families and
parameters. For each discrete series block, `isSegmentQuotient_self_zero`
identifies it as a length-one segment quotient of itself at exponent zero.
The quotient duality premise supplies its self-pairing as well as the
pairings between the original and reflected segment quotients. The proof
applies Hermitian transposition to obtain the injective map.
