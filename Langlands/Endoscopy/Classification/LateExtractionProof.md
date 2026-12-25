# Recovering the shifted value at zero

This proves `LateExtractionStatement` by finite linear algebra. The source
and normalization of the restricted comparison are given in `LateExtraction`.

For each fixed distinguished test, remove the proper contribution and move
the component sum through the linear combination map of the auxiliary traces.
Their linear independence makes this map injective. Evaluate the resulting
equality of finitely supported functions at the chosen label for a character
$\xi$. The prescribed auxiliary value cancels the root character, leaving
$\xi(y)$ times the distinguished value in the sum over $y$.

Finally sum over all $\xi$ and interchange the finite sums. Character
orthogonality gives zero off the origin and the order of the component
group at the origin. This order cancels the averaging denominator. The
orbit count remains, including for even orthogonal data. The argument does
not require the chosen labels to be distinct, or a finite support uniform
in the distinguished test.
