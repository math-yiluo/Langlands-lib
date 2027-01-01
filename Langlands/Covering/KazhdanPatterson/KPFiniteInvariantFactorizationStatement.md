# Smooth factorization preserving finite left symmetries

Let $F$ be a number field and $G$ an affine, locally finite type, connected
reductive group scheme over $F$. For an adelic test function $f$ in the
sense of `IsAdelicTestFunction`, the proposition
`KPFiniteInvariantFactorizationStatement` asks for finite families of
compactly supported continuous adelic tests $u_i,v_i$ with

$$
f(g)=\sum_{i=1}^n\int_{G(\mathbb A_F)}u_i(a)\overline{v_i(g^{-1}a)}\,da,
$$

where $da$ is `Measure.haar`. For every finite adelic element $k$ such that
$f(kx)=f(x)$ for all $x$, each $u_i$ must satisfy $u_i(kx)=u_i(x)$ for
all $x$. Here $k$ acts through `ofFinite`, with identity at infinity.
The second family has no corresponding invariance requirement.

This is an internal refinement of
`IsAdelicTestFunction.exists_eq_sum_convolution` in `AdelicDixmierMalliavin`.
Averaging the first factors over the finite adelic stabilizer of a nonzero
test preserves the sum. Inverting and conjugating the second factors gives
the convention for products of operators with adjoints. The first factors
can then carry the same outside-place symmetry as $f$ in the ordinary
rank-two spectral expansion.
