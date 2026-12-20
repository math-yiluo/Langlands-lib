# Mixedness and the middle perverse t-structure

Fix a separated finite type scheme $X$ over a finite field $k$, a prime
$\ell$ invertible in $k$ and an embedding of the coefficient field into
$\mathbf C$. The middle t-structure on bounded constructible arithmetic
complexes restricts to the mixed subcategory. More precisely,
`MixedTruncationStatement` asserts that for a mixed complex $K$, both
${}^p\tau_{\le n} K$ and ${}^p\tau_{\ge n} K$ are mixed for every
integer $n$. It also states that $K$ is mixed if and only if every
${}^p H^i K$ is mixed. Mixedness uses `ArithmeticMixed`, so weights are
tested through the canonical Weil realization.

The truncation assertion is the middle perversity form of Beilinson,
Bernstein and Deligne, *Faisceaux pervers*, §5.1.7(i), p. 126, with a
fixed embedding as in `WeilMixed`. Perverse cohomology uses two
truncations and a shift. The converse follows by the finite extension
argument of `PerverseExtensionsStatement`. The assertion concerns
mixedness without specifying weight bounds on the truncations.
