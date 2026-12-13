# Block compatibility of the corrected star map

`Langlands.KazhdanPatterson.kpStarBlockCompatibility` proves
`KPStarBlockCompatibilityStatement`. For the covers and either Hilbert
pairing convention of that statement, let \(B\) be a nonempty block
shape, \(z=(z_i)_i\) a Levi element, and \(x=\operatorname{diag}(z_i)_i\).
If \(x^n\) is regular semisimple, then for every coefficient-preserving
comparison \(m\) over the Levi embedding,
\[
 x^*=P_m((z_i^*)_i).
\]
The proof uses the given comparison and works uniformly in the integer
determinant twist \(c\). It requires no additional identities for the
untwisted Steinberg cocycles.

## Powers in the cover

For a central cocycle \(\sigma\) define
\[
 C_\sigma(g)=\prod_{j=0}^{n-1}\sigma(g^j,g),\qquad N=\binom n2.
\]
Induction gives \((C_\sigma(g),g^n)\) as the coordinates of the
section lift raised to the \(n\)-th power. If \(m\) compares \(\sigma\)
to \(\tau\) over \(\phi\) and fixes coefficients, `coeff_map` gives
\[
 C_\tau(\phi(g))=C_\sigma(g)\,m.\mathrm{cochain}(g^n).
\]
Indeed the homomorphism sends the section lift to a lift of \(\phi(g)\).
All such lifts have the same power by `pow_eq_kpNthPowerLift`, since
\(n\) kills the coefficient group.

Multiplying the cocycle values in the product by \(u^j\) contributes
\(u^N\). For \(d=\det g\), the determinant twist therefore contributes
\(T(g)=(H(d,d)^c)^N\). `kpDeterminantStarCorrection` is exactly
\(T(g)^{-1}\), so `star_block_left` gives the coefficient of each block
star as \(s(z_i)C_{\kappa_i}(z_i)\), where \(s\) is one in odd degree
and the image of `kpStarSign` in even degree.

## Cross terms and the comparison

Write \(d_i=\det z_i\). For the Levi cocycle, `coeff_levi` expands the
internal product and the torus pairing to obtain
\[
 C_{\rm Levi}(z)=\Big(\prod_i C_{\kappa_i}(z_i)\Big)W T(x),
 \qquad W=\prod_{i<j} H(d_i,d_j)^N .
\]
`sign_levi` proves \(s(x)W=\prod_i s(z_i)\). For odd \(n\), the
exponent \(N\) is a multiple of \(n\). For even \(n\), it equals
\((n/2)(n-1)\). By `kpHilbertPairing_pow_half`, either choice of \(H\)
then contributes precisely the embedded quadratic Hilbert symbol for
each pair, since \(n-1\) is odd. `kpStarSign_leviEmbedding` gives the
same pair product in the ambient sign, so these factors square to one.
Its proof in `KPStarBlockSign` uses the full regularity hypothesis and
the spectral calculations of `KPStarSpectralSign`, `KPStarSpectralProducts`
and `KPStarTensorSymbol`.

`ambient_left` now applies `coeff_map` and cancels \(T(x)\) against the
ambient correction. The result is the product of the block star
coefficients times \(m.\mathrm{cochain}(z^n)\). This is the left
coordinate of the stated central product map after unfolding the
projection and forgetting subgroup memberships. Indeed the tuple of
right coordinates is \(z^n\) by `projection_kpTwistedStarMap`.
The embedding sends it to \(x^n\), also the right coordinate of the
ambient star. Extension extensionality gives the equality.

## Source

J. Zou, *Local metaplectic correspondence and applications*, Math. Z.
**305** (2023), article 43, [doi:10.1007/s00209-023-03368-6](https://doi.org/10.1007/s00209-023-03368-6),
§2, formula (2.1), p. 5, and §3.1, Lemma 3.5, p. 11. The correction
uses the normalization of `KPCharacterLift` as in the paired statement.
