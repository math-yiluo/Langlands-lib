# The centralizer character in product coordinates

`kpIntegralHilbertProduct` is the character of a product of general linear
groups over finite extensions $L_i/F$ given by

$$
y \longmapsto \prod_i \omega_{x_i}(\det_{L_i} y_i).
$$

Here $\omega_{x_i}$ is `kpIntegralHilbertWeight` with scalar $x_i$, using
the given power $k$ of the Hilbert pairing and identifying the roots of
unity with those of the base field. Each determinant is taken over its own
extension field. The character is multiplicative by commutativity of the
target.

`kpIntegralCentralizerProductWeight` calculates the commutator of lifts of
$s^n$ and $\varphi(y)$ as this product. The cocycle on diagonal matrices must
have the indicated torus formula. The local extensions are finite separable
with compatible valuations, and each must have a uniformizer coming from
$F$. The roots of unity and the valuation conditions on $n$ are assumed as
in the single-factor calculation. The action of $s^n$ is scalar by units
$x_i$ in the given coordinates. The map $\varphi$ acts in these coordinates
by the given general linear factors, and takes integral tuples into the
base of a splitting containing $s$. All factor ranks are positive.

This calculation derives the product of the determinant weights used in
Kazhdan and Patterson, *Towards a generalized Shimura correspondence*, proof
of Theorem 5.2, p. 212. The proof compares characters by restricting to each
factor. Diagonal matrices of valuation-one entries and their inverses have
integral entries. The extension-field coordinate selected in a factor gives
a block by `scalarCoordinateLevi`, with determinant the norm of the scalar.
The diagonal test on an inherited uniformizer scales exactly this coordinate,
so it becomes the required block scalar under the same change of basis.
`kpIntegralCentralizerWeight_hilbert_of_blockScalar_uniformizer` now gives
the character on the factor. All other terms of the product evaluate to one.
