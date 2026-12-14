# Orbital pushforward on a stabilizer domain

`IsOrbitProduct j μ κ ξ p` records a product formula for integration on a group
$H$. For a measurable section $c$ the map $(k,x)\mapsto j(k)c(x)$ takes
$\kappa\times\xi$ to $\mu$. The projection $p$ takes $j(k)c(x)$ back to $x$
for every $k$ at almost every $x$.

Suppose $j:K\to H$ is a measurable injective homomorphism, $\Gamma$ a
countable subgroup of $K$, and $s$ a measurable set meeting each left
$ j(\Gamma)$-orbit exactly once. With the measurability and s-finiteness
hypotheses of `IsOrbitProduct.map_restrict`, for left invariant $\kappa$ and
any fundamental domain $D$ for $\Gamma$ in $K$ we have
$$p_*(\mu|_s)=\kappa(D)\,\xi.$$

This is a measure-theoretic consequence of Mathlib's fundamental domain and
product measure formulas. `isFundamentalDomain_mul_preimage` pulls the strict
orbit condition back along $k\mapsto j(k)y$ using injectivity. On a measurable
base set, `Measure.prod_apply_symm` integrates the measures of these slices at
$y=c(x)$. By `IsFundamentalDomain.measure_eq` each contributing slice has
measure $\kappa(D)$. Outside the base set the slice is empty almost everywhere.
