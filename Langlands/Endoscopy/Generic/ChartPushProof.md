# The compact tensor identity from a split chart

`chartPush` proves `ChartPushStatement`. Its normalization comes from the
finite product quotient $R\times S$ of `latticeQuotient`, with index
identity $|R|^2\delta=m^d$, and the tensor calculation of `factoredPush`.
The character conditions of `factoredPush` come from `chartCommutator`.

For large $n$, put $J=e(t_n L)$ and $K=e(t_nD(L))$. The compatibility
of the two charts implies $f(0)=1$ by injectivity of $\iota$. Thus the
shrinking compact sets $f(t_n Z)$ eventually lie in $V$. Also

$$\iota^{-1}(J)=f(t_n Z).$$

Indeed, in the chart a point fixed by $\theta$ has its moving coordinate
equal to its negative. Both chart arguments are in the source by uniform
shrinking and stability of the product lattice under negation in that
coordinate. Characteristic zero forces this coordinate to vanish, and
chart compatibility and injectivity identify the point in $H$. The
opposite inclusion uses the zero moving coordinate directly. By the
fixed-point property of `latticeQuotient`, $\iota(K_c)\subseteq K$.

Write $x=\mathrm{Ad}(a)$ and $y:K\to K_C$ for its surjective restriction.
The left and right invariances of Haar measure imply
$\mu(K_C)=\mu(K)=\delta\mu(J)$. The quotient from `latticeQuotient` has
kernel $K$ and pure representatives that conjugate into $U$ and $Q$.
The same result gives $g\theta(g)^{-1}\in K$ for $g\in J$ and the
required index identity. Conjugation by $a$ commutes with $\theta$, so
these inclusions pass to the conjugated groups.

Apply `FactoredPush.invariant` using factorization and preservation of
both factors and the character. The pulled back character $\eta_C\circ y$
is twist invariant on $K$. Its conductor bound is precisely the given
bound after undoing $x$. Apply `chartCommutator` to this character. Since
$x$ preserves commutators, the resulting fixed-element and double
commutator identities pass to $K_C$ by surjectivity of $y$. The bounds
on $n$ were chosen uniformly before $a,C,c$.

Finally apply `factoredPush` with the given intertwining test and fixed
character comparison. Its parameter $\tau$ is $m^d$, giving the stated
scalar $r$ and the twisted translation of the compact test.
