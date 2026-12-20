# Rational conjugates commuting with a regular toral vector

Let $G$ be an affine group scheme over a field $F$, locally of finite
type, and let $x\in\mathfrak g(F)$ (`RationalLie.Space G`) satisfy
`RationalLie.IsRegularToral G x` from the module
`RegularToralOrbitClosed`. `RationalLie.RegularToralCommutingFiniteStatement`
says that the set
$$\{s\in\operatorname{Ad}(G(F))\,x \mid [s,x]=0\}$$
is finite. No topology is involved and $F$ is arbitrary.

This file states the theorem and does not prove it.

## Intended proof

Choose $K$, the split pinning $p$ with torus $T$, $\xi$ and $g$ as in
the predicate, and pass to $\mathfrak g(K)$. The map
$\mathfrak g(F)\to\mathfrak g(K)$ is injective, so it suffices to bound
the images. Conjugating by $g$ turns $x_K$ into $\xi$.

1. Since $d\alpha(\xi)\neq 0$ for every root $\alpha$, the root space
   decomposition shows that the centralizer of $\xi$ in $\mathfrak g(K)$
   is $\mathfrak t=\operatorname{Lie}(T)(K)$.
2. Let $s=\operatorname{Ad}(h)\xi$ with $h\in G(K)$ commute with $\xi$.
   Then $s\in\mathfrak t$. The centralizer of $s$ is
   $\operatorname{Ad}(h)\mathfrak t$. It contains $\mathfrak t$ and has
   the same dimension, so it equals $\mathfrak t$.
3. The scheme-theoretic centralizer $C_{G_K}(\xi)$ contains $T$ and
   has Lie algebra $\mathfrak t$. So it is smooth with identity component
   $T$, and the same holds for $s$. As
   $C_{G_K}(s)=hC_{G_K}(\xi)h^{-1}$, the point $h$ normalizes $T$.
4. Hence $s$ lies in the orbit of $\xi$ under the Weyl group of
   $(G_K,T)$, which is finite.

This argument uses no hypothesis on the characteristic of $F$. If some
root has $d\alpha=0$, as the root of $\mathrm{SL}_2$ does in
characteristic $2$, then no $\xi$ satisfies the predicate, and the
statement holds vacuously for that pinning.
