# Duality, shifts and proper direct images of pure Weil complexes

Fix a finite field $k$, an invertible prime $\ell$, an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$, and a separated finite type
$k$-scheme $X$. We work in `AlgebraicGeometry.WeilComplex k ℓ X`, the bounded
constructible category in the derived category of pro-étale Weil sheaves.
`weilDual` uses the exceptional adjunction for the structure morphism to
form the Verdier dual $D_X K$.

For $w\in\mathbf R$, the upper bound `K.IsMixedOfWeightsAtMost ι w` asks
that every ordinary cohomology sheaf $H^j K$ admit a finite filtration by
punctually $\iota$-pure quotients of weights at most $w+j$. `WeilWeightGE`
tests the upper bound $-w$ on $D_X K$. `WeilPure` requires both tests.
These conventions adapt Beilinson, Bernstein and Deligne, *Faisceaux
pervers*, Astérisque 100 (1982), §5.1.8, pp. 126–127, to real weights
relative to one embedding. They do not impose algebraicity and a test at
every embedding.

`WeilWeightsStatement` asserts the following consequences in this category.

* $K$ is pure of weight $w$ if and only if $D_X K$ is pure of weight $-w$.
* For each integer $n$, $K$ is pure of weight $w$ if and only if $K[n]$ is
  pure of weight $w+n$.
* For a proper $k$-morphism $f:X\to Y$ between such schemes, if $K$ is pure
  of weight $w$, both $Rf_!K$ and $Rf_*K$ are pure of weight $w$.

The last part uses the upper weight estimate for compact direct images and
its dual, as in §5.1.13, p. 128. The input estimate here is the one for Weil
complexes in `WeilConjectures.DeligneLaumon.Reduction.DirectImage`.
