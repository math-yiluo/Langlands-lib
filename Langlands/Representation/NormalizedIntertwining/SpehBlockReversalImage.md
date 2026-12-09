# Cancelling the sort in the Speh reversal image

The segment diagram of Mœglin and Waldspurger first sorts the fine parameters,
then returns them to their original segment order before reversing each
segment. The reversal image can therefore be described in the original fine
coordinates.

`normalizedHolomorphicAt_of_unsortedSegmentReversalImage` transports the
reversal-image comparison along the equalities of shapes, block families and
parameter maps obtained by cancelling the sort. It compares the two
regroupings on pure tensors using the entries in the same segment positions.
This identifies their coefficient maps on every tensor. The same transport
takes regular values to regular values and preserves equality of ranges.
The theorem then applies descent from the square-integrable diagram.

Source: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l’École normale supérieure 22 (1989), §I.8, p. 634.
