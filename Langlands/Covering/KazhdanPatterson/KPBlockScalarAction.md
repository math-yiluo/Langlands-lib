# The positive split centre of a normalized block model

Let $B$ have block sizes $d_i$ and let $z(t)$ be the common scalar at the infinite places with positive real entry $\exp(t/[K:\mathbf Q])$. Its idele norm is $e^t$. The definition `kpInfiniteScalarHeight` records the vector $(d_i t)_i$ of logarithmic block determinant norms in multiplicative notation. It comes from the restriction of the determinant characters to the diagonal centre.

`kpInfiniteBlockSection_scalar` identifies the section at this vector with $z(t)$. Every ratio of determinant norms in the block modulus is one, since both sides have logarithm $d_i d_j t$. Consequently `kpInfiniteInducingScalar_centre` gives the normalized inducing factor at shift $a$ as

$$
\exp\left(\mathrm i t\sum_i d_i a_i\right).
$$

For normalized block orbits `HasKPNormalizedBlockOrbits.centre` first proves the operator identity $J\pi_a(z(t))P_a = \exp(\mathrm i t\sum_i d_i a_i) J$. Here $P_a$ projects onto vectors fixed by the level and $J$ is the specified map to sections. On a dense family of vectors move the scalar past the compact argument, then use equivariance of the representing functions and triviality on the split section. Boundedness extends the identity.

For `KPCompactInducingData` the fibre return map is a left inverse to $J$ on fixed vectors. Commutation with the finite action keeps these vectors fixed after translation by $z(t)$. Applying the return map proves `centre`. In `fixedCentre` replacing $a$ by $a+x$ for $x$ in the kernel of the weighted sum leaves the factor unchanged. Finally `test_centre` applies this to the image of the smoothed test, which is fixed by left level invariance of its finite part.
