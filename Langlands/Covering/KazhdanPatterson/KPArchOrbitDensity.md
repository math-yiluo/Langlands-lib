# Height densities and orbital integrals at one infinite place

Let $p$ and $q$ denote the selected place and complementary projections. With additive Haar measure on the local field and Haar measure on the unitary group, `orbital` integrates $v(n(x)a(t)k)$ over $x,k$. Here $n$ is the upper shear and $a$ is `axis`. Both measures can have arbitrary Haar normalizations.

`orbit_move` absorbs a shear and a unitary translation into the integration parameters. Using `exists_move`, this gives `orbit_separated` for a function $v(p(g))b(q(g))$. Its orbit integral equals $b(q(g))$ times the orbital integral at $H(g)$. If the separated function is continuous with compact support and $b(1)\ne0$, evaluating on the axis and dividing by $b(1)$ gives continuity of the orbital integral.

Write $D_v$ for the height density of $v(p(g))b(q(g))^2$ and $O_v$ for `orbital` applied to $v$. For continuous $b$ with $b(1)\ne0$ and continuous compactly supported separated functions for both $v$ and $w$, `orbital_density` proves
$$D_v(t)O_w(t)=D_w(t)O_v(t).$$
This is the specialization of `kpOrbitIntegral_density` using the compact parameter bounds and Haar invariance of `move`. Parameter reversal preserves the product measure by negation invariance and inversion invariance on a compact group.
