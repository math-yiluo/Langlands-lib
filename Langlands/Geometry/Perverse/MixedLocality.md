# Local mixedness and generic Verdier duality

Let $k$ be finite, $\ell$ a prime invertible in $k$, and fix an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. For a scheme $X$ locally
of finite type over $k$ and $x\in X$, `WeilMixedNear` means that a
bounded constructible Weil complex $K$ becomes $\iota$-mixed upon
restriction to some Zariski open neighbourhood of $x$. The neighbourhood
and its upper weight bound may depend on $K$ and $x$.

`MixedLocalityStatement` assumes $X$ separated of finite type over $k$.
The complexes mixed near $x$ form a strictly full triangulated
subcategory. A complex is mixed on $X$ if and only if it is mixed near
each point. If $X$ is integral and $K$ is mixed, the statement also
asserts that its Verdier dual $D_X K$ is mixed near the generic point,
equivalently on some dense open of $X$.

These assertions isolate the local and generic arguments in Deligne,
*La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§6.1.3–6.1.9,
pp. 244–245. The formulation for duals of Weil complexes uses generation
by punctually pure sheaves and the smooth lisse duality calculation.
It makes no assertion about mixedness of the dual on the remaining
closed subset.
