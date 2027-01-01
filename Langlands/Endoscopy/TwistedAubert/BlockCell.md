# The cell construction in GL block coordinates

For a block shape $B$ and a smooth representation $X$ of its product Levi,
`CellMap.covariance` is the representation of the upper block parabolic
acting on the values of normalized induced sections. It inflates $X$ by
the diagonal-block projection and multiplies by the positive half-modulus.
This is the existing `inducingRepresentation` with the field's normalization.

`CellMap.blockRepresentatives` specializes `CellMap.representatives` to
this action and the lower block radical. Its projection $q$ is arbitrary
subject to invariance by the lower radical. For the same involution and
section hypotheses as in the general lemma, the map obtained on the Levi
space covers the projections of sections supported on the product of the
upper parabolic and the lower radical. The simultaneous representative
formula uses the positive block half-modulus on the product Levi.

To get the levels needed there, factor the inverse of an element in a
sufficiently small block Iwahori subgroup into lower, diagonal and upper
factors. Inverting gives an upper parabolic factor followed by a lower
factor still in the subgroup. Inverse transpose reduces the trivial
intersection to the corresponding statement for the opposite parabolic
and the upper radical. It also transports the lower radical's Haar character
to the upper one. The general GL modulus formula identifies the latter
with the explicit block modulus. On the embedded Levi the upper half-modulus
after inverse transpose is the reciprocal of the original, proving the
required balance. Finally the continuous Levi projection and the identification
of the embedded and product Levi actions give the stated coordinates.
