# Rational corrections with multiplier one

Let $f:G\to D$ be a homomorphism of affine group schemes over the rationals.
Suppose the adelic map is open and $f$ is surjective at each finite completion.
For a homomorphism $j:U\to D$ from a torus,
`exists_mul_map_inv_eq_torus_rational` shows that for $z\in U(\mathbb A)$
there are $x\in G(\mathbb A)$ and $d\in U(\mathbb Q)$ with
$$
j(z)f(x)^{-1}=j(d).
$$

This is a refinement of the argument in `AdelicTorusOpenImage`. The image
of $f$ at infinity is open. The set of $t$ with $j(t)^{-1}j(z)_\infty$
in this image is therefore open and contains $z_\infty$. The density theorem
`denseRange_infinite_rational_of_isTorus` supplies $d$ in this open set.
Lifting the resulting infinite component and dividing it out leaves only
a finite adelic component, which lifts by `ofFinite_mem_range_of_isOpenMap`.

For the norm-multiplier scheme of a simple rational algebra with an involution
of the second kind, `sliceTargetMultiplier` evaluates the multiplier character
on the subgroup where its adelic norm is one. The character itself can take
nontrivial values there. `exists_mul_sliceMap_inv_mem_multiplierFiber` treats
points whose character value is one. It assumes the above conditions on $f$
and that $f$ pulls the character back to the source similitude multiplier.
The map `normMultiplierFiberHom` from the exponent-zero torus parametrizes
the fiber over one, so the correction $j(d)$ is both rational and of
multiplier one. By the product formula and `characterNorm_comp`, the lift
$x$ has multiplier of adelic norm one. Transporting $x$ to the slice gives
the stated rational correction in the fiber.
