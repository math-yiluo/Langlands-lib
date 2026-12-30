# A common finite span of Hecke operators

`CountChart.CMHarrisHeckeOperatorSpanStatement` concerns a fixed small level
$U$ of the Harris CM tower for division data. Let $J$ be its ordinary subgroup
`(inverseOpposite U.obj).subgroup`. For $g_x$ in any family of adelic labels,
write $D_{i,\lambda}(g_x)$ for the action of the characteristic function of
$Jg_xJ$ on the $J$-fixed vectors of degree $i$ tower cohomology after extending
scalars from $K_\lambda$ to itself, as in the Hecke–Frobenius traces.

Given $N$, there is a finite set $t$ of indices such that for every $x$ there
are $b_y\in K$ with

$$D_{i,\lambda}(g_x)=\sum_{y\in t} b_y D_{i,\lambda}(g_y)
\qquad (0\le i<N,\ \text{all }\lambda).$$

The coefficients act through the canonical map $K\to K_\lambda$. The same
coefficients in every degree allow one to take alternating traces after
composition with other operators. The finite set can therefore be chosen
before excluding any comparison primes. This applies also to an infinite
family of regular labels at a refined level. The level has volume one, so
a label in $J$ acts by the identity, without any index factor.

This is a linear algebra consequence of the common model in
`CMHarrisTowerSemisimpleHeckeModelStatement`. The cohomology and Hecke
conventions come from Harris–Taylor, *The Geometry and Cohomology of Some
Simple Shimura Varieties*, III.1–2, pp. 90–95, and Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, §1, pp. 654–656
and §5, pp. 661–663. The uniform finite subfamily assertion is derived here.
