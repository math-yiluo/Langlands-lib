# The leading segment and tail as two outer blocks

The outer blocks consist of the first whole segment and the aggregate of
the remaining segments. For a permutation \(q\) of the fine tail positions,
the leading inner data keep their original order and the tail inner data
are reordered so that position \(j\) carries the datum at \(q(j)\).
The outer parameter is zero, so the inner parameters carry the full
segment exponents.

`leadingFlattenedData` identifies the flattened shape, the inducing blocks
and the parameters with the original fine data in this new order. The
identification uses the same labels for sizes, blocks and exponents, and
the labels have equal numerical positions on both sides.

`DiscreteSeriesLeadingRefinementStatement` says that the block-diagonal
inner permutation is the full segment reversal composed with the tail
reordering \(1\oplus q\). The leading block acts by reversal, and the tail
acts by \(w_{\mathrm{tail}}q\), where \(w_{\mathrm{tail}}\) reverses each
tail segment. The proof checks the action on the two intervals of fine
positions using the flattening labels.

These are the inducing-data and permutation identifications for the
reduction to the remaining segments in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), Lemma I.8(ii), printed pp. 636–638.
