# Multiplicity on a formal disc

`LineFrameSection.discIdeal d I` is the ideal of the pullback of an ideal sheaf
`I` along a disc `d`, expressed in the power series ring by the affine global
sections isomorphism. The calculation is local and works for a disc into an
arbitrary scheme as soon as its centre is a closed point and its truncation
modulo the square of the coordinate is a closed immersion.

Let the centre be $P$ and write $T$ for the coordinate. On an affine open
containing $P$, the disc is given by a ring homomorphism $\varphi$ into
$K[[T]]$. The ideal of $P$ is the inverse image of $(T)$. The closed immersion
on the length-two truncation gives a lift of $T$ modulo $T^2$. Its image is
$T(1+Tb)$ for some $b$, and the second factor is a unit by its constant
coefficient. Thus the image ideal is exactly $(T)$.

For a different closed point $Q$, use an affine neighbourhood of $P$ in the
complement of $Q$. The disc factors through this neighbourhood because the
source is the spectrum of a local ring. The ideal of $Q$ becomes the unit ideal
there. The image of a product of ideal sheaves is the product of the image
ideals, as one sees on any affine neighbourhood of the centre.
`discIdeal_divisor` now follows by induction on the finite sum of points in an
effective divisor $E$. Its image ideal is $(T^{E(P)})$.

Finally `order_of_span` identifies the order of any generator with the
exponent, using association of two generators of the same principal ideal and
additivity of power series order under multiplication. This is the local
multiplicity computation used in `LineFrameDegreeProof`.
