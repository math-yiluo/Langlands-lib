# From the unipotent factor to its logarithm

`jordanLogarithm` proves [`JordanLogarithmStatement`](JordanLogarithm.md),
the logarithm step of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.2, p. 142, and the pointwise stabilizer calculation for §4.4,
p. 145. It applies the reduction `jordanLogarithmOfFixed` to the proofs
`primeToFixed` of `PrimeToFixedStatement` and `localExponential` of
`LocalExponentialStatement`.

`jordanLogarithmOfFixed` deduces `JordanLogarithmStatement` from
`PrimeToFixedStatement` and `LocalExponentialStatement`, using
`exponentialNaturality`. Its argument is as follows.

Write $\delta=g\xi$. The two translation laws imply by induction
$$
i(\alpha^m(x))j(\xi)^m=j(\xi)^m i(x).
$$
If $j(\xi)^m=1$, injectivity of $i$ makes $\alpha^m$ the identity on
$G(F)$. Density of rational points of the smooth connected affine group
and reducedness give equality of morphisms. Thus the order bound for the
connected fixed group applies.

Write $k:D\to G$ for its inclusion. The representation of the fixed
functor shows that $k$ maps rational points into the fixed group.
Conversely, $g$ is fixed by commutation of the factors. The lifting part
of the fixed-group theorem gives a topologically unipotent preimage $d$.
The closed subgroup inherits the prime bound. The local exponential on
$D$ gives a unique logarithm of $d$, and injectivity on points shows
that this logarithm is unique even with just the image $g$ specified.
Naturality gives its image in the ambient Lie algebra and the exponential
there.

Finally, $k(x)$ centralizes $\xi$, so it centralizes $\delta$ exactly
when $k(x)gk(x)^{-1}=g$. By equivariance of the exponential graph and
uniqueness of the exponential, a point fixing the logarithm satisfies
this equality. Conversely the equality makes the conjugate logarithm
another logarithm above $g$, so uniqueness gives the stabilizer identity.
