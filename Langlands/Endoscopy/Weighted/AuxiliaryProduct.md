# The standard comparison on a product of auxiliary places

This is the finite product step in splitting off the auxiliary places
in Halleck-Dubé, Lemmas 16.14–16.15, pp. 154–155, for Theorem 16.6,
p. 152. It derives the comparison on the removed block from comparisons
on individual factors.

`Auxiliary.Comparison` uses a single table of ordinary values on subsystems.
The table must give all face values on the induced rows, including the
additional rows needed inside proper Levis. Its endoscopic expansion must
give the original block at every Levi. The unweighted value of the
original block must be nonzero. These conditions involve neither the
parameter at the retained place nor its class character.

`LeviCoset.evaluate_congr` shows that the expansion at a Levi depends
only on the admitted nodes there. Indeed, reconstructing from the
stable values recovers the ordinary table, and the admitted nodes are
closed under proper elliptic children. The expansion of a convolution
is computed by `InvariantCut.evaluate_convolution`. Apply endoscopic
splitting to the two tables and their convolution on a two-part partition,
using `convolution_ordinary`, and rewrite the determinant in the fixed
spaces.

`Comparison.product` now multiplies the measured blocks on all rows.
`InducedDatum.product_nodeAt` gives the face values of the convolution.
The expansion agrees with the original measured product by
`LeviBlock.product_value`, and `LeviBlock.product_bot` makes the bottom
value a product of nonzero numbers.

For any regular retained parameter, `Comparison.compares` recovers the
compatibility of the removed values and their comparison from this
table, given the comparison on the whole set. Finally,
`equation_of_productList` iterates the construction on a nonempty list,
then applies `Auxiliary.equation` with the face-model hypothesis.
The list describes the measured factors. The theorem assumes the whole
comparison for their product and does not construct the global places
or establish the individual comparisons.
