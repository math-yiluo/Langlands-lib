# Standard power double cosets on the cover

For $0\le i\le r+1$, let $a_i$ be the diagonal tuple with $i$ initial entries
$\varpi$ and all remaining entries one. The intended choice is a uniformizer.
Write $m(a)$ for `kpDiagonalHalfModulus` and $s$ for the cocycle section. Then
`kpCoverStandardTest` is the compact-open corner element

$$
\frac{m(a_i^n)}{m(a_i)}
\frac{1_{K s(\operatorname{diag}(a_i^n))K}}{\mu(K)}.
$$

The ratio comes from the two basis normalizations in `HasKPSphericalTransfer`.
`kpCoverStandardTest_normalization` recovers the covering half modulus upon
multiplying the test by the linear half modulus. Here the function is on the
whole group and has compact support. The central-character transfer uses
functions with compact support modulo the centre. The normalization identity
alone does not compare the two actions.

The zeroth test is the corner unit. For the last test the half moduli are both
one, and the representative is `scalarPowerLift`, which is central since the
coefficient group has exponent dividing $n$. Double-coset multiplication for
normalizing elements gives an inverse represented by the inverse scalar lift.
These two calculations give the hypotheses for `kpSphericalTestParameter`.

`kpCoverStandardParameter` records the resulting scalar tuple in standard
Hecke coordinates for a specified $p$-adic field. The construction permits an
arbitrary choice of that field and requires a fixed line. Under unitarizability
and inversion invariance of the Haar measure, `kpCoverStandardParameter_letters`
gives the bounds and the scalar action of both the tests and their adjoints.
