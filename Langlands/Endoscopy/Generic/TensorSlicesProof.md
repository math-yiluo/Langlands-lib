# Rectangles isolate pairs of regular orbits

`tensorSlices` applies `orbitTensor` to each pair of terms, then uses
`finProdFinEquiv` to index the resulting row by a single finite ordinal.
For a row with any such indexing, `value_prod` tests the asserted equality
of distributions on a finite sum of pure tensors. On each pure tensor the
weighted sum over pairs factors by the term identities and the distributive
law for finite sums.

Fix a pair of regular indices. Take the rectangle of the two isolating
sets. It is compact and clopen. Its characteristic function is the tensor
of the two characteristic functions by `rectangle`. Consequently its
regular mass at the chosen pair is the product of the two nonzero masses,
and at every other pair a factor vanishes.

For the incident pair of row terms multiply the two weight identities.
`slice_prod` applies the rectangle volume equality to the two inverse
images under square dilation, then passes to real volumes and complex
scalars. The discriminant power splits because the regular dimensions
add. On the common tail of the two sequences the normalized masses
therefore multiply as claimed. Any term meeting the dilated condition
in both coordinates has the designated index in each coordinate, so
all other terms miss the rectangle on that same tail.
