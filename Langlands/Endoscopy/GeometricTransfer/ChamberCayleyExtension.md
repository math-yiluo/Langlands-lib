# Sector extensions of the invariant integral

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123 use smooth
extensions of normalized orbital functions on individual chambers.
Here the function is the Library's ordinary invariant integral on the
rho cover for a connected real group. `Source` fixes a theta-stable
Cartan, positive system, base lift, Iwasawa coordinates and compatible
measures. This result concerns this normalization. Comparison to a
particular system of twisted or stable orbital integrals requires
additional identities.

`Source.extension` gives a `Source.Extension` for any Schwartz function
and any sign pattern of the imaginary walls at the base lift $x$.
Its first function $E$ is smooth on the imaginary-regular part of the
cover and agrees with the invariant integral at regular points. Its
second function $g$ is smooth with bounded derivatives on the whole
real Cartan Lie algebra of the zero group. Near the origin inside the
sector it satisfies

$$g(Z)=E(x\exp_{\rho}(Z)).$$

In particular `Extension.sectorValue` gives the regular value identity
with scalar one and the identity coordinate map.

Part (a) of `invariantIntegralRegularity` gives $E$ and bounds its
Schwartz seminorms. Use weight zero for each word of derivatives.
The right side is finite by the Schwartz condition on the test,
including the bounds for negative real weights. In exponential
coordinates, `rhoCoverIteratedDerivative_mul_rhoCoverExp` identifies
these derivatives with iterated line derivatives. On an open subset of
the imaginary-regular region these give the evaluations of Fréchet
derivatives. Bounding them on all tuples of basis vectors bounds the
operator norm at every order. `imaginary_regular_iff` supplies a
neighborhood on which this applies inside the sector, so
`Walls.extend_sector` gives $g$.

For any ray directed into that sector and any tuple of directions,
`Extension.tendsto_word` identifies the corresponding derivative of
$g$ at zero with the limit of the word derivative of $E$ on the lifted
ray as the positive parameter tends to zero. Indeed the functions
agree on an open neighborhood of each sufficiently small positive ray
point. Their word derivatives there agree by locality, and the
Fréchet derivatives of $g$ are continuous through zero.
