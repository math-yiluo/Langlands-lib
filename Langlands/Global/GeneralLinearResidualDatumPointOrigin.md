# The value at zero of the ordinary two-block integral

For two blocks of rank $r+1$, `HasBlockSwapPointOrigin F r φ` asks, at every
adelic point $g$, for an analytic continuation of
$$
(s-1) I(s,\varphi,g)
$$
to a neighborhood of the closed right half-plane, with value $\varphi(g)$
at zero. Here $I$ is `blockSwapPointIntegral`, the ordinary standard integral,
and the section at $g$ is read via `blockSwapSchemeSection`. Agreement with the
integral is required on some right half-plane depending on $g$. The positive
sign in this condition comes from the value $-1$ of the clearing factor at zero.
The condition is derived from `HasBlockSwapLeviOrigin` by removing the Levi
normalization and allowing an arbitrary evaluation point.

## Comparison with the normalized slice

Let $z,z'$ be Levi tuples with their components exchanged, and let $H$ be
`leviHalfCharacter`. For a section of a cuspidal pair and compact additive
adele quotient, `exists_blockSwap_normalizedLevi_eq` obtains a point $g$
representing the Levi embedding of $z'$ such that for every $s$,
$$
H(z)^{-1} I_{\mathrm{Levi}}(s,\varphi,z)
= H(z')^{-1} (M(s)\varphi)(g).
$$
The source and target shapes coincide since the ranks agree. The proof checks
on the two blocks of matrix indices that conjugation by the Weyl representative
sends the target Levi point to the source tuple $z$. It then uses
`intertwiningOperator_levi_mul` for the two parabolics. The two parameter powers
for the negative half-modulus are the indicated inverse characters by
`datumHalfModulus`.

`HasBlockSwapPointOrigin.levi` multiplies the pointwise continuation by
$H(z')^{-1}\exp(-s h(g))$, where $h$ is `blockSwapLineTargetHeight`.
The formula `blockSwapIntertwiningOperatorOnLine_eq_exp_mul` identifies the
result on the half-plane of agreement. At zero the exponential is one,
so the value is the normalized slice at $z'$ with compact argument one.

Finally `hasOriginSign_of_point_origin` assumes the pointwise identity for all
split-trivial realizations $T,T'$ in the same cuspidal class and all sections
of $T$ paired with `dualRealization T'`. Equality of the positive-rank classes
first identifies the two ranks and then identifies the fixed-rank classes.
The comparison therefore supplies the hypothesis of `hasOriginSign_of_levi_origin`
for each adjacent swap. The pointwise value itself is an assumption here.
