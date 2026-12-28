# Adapted frames for split height gradients

`HeightGradientStatement` takes the proper-Levi induction data for an affine
locally finite type group scheme $G$ over a number field $F$. Write $K$ for
the specified maximal compact subgroup of the adelic group and $K_\infty$
for its inverse image under extension by the finite identity. There is a
finite adapted frame $X_i$ at infinity with compact indices $J$ for
$K_\infty$. Thus the vectors span, those indexed by $J$ are tangent to
curves in $K_\infty$, and the signed sum of squares is central. There are
directional flows $c_i$ for their projections `normOneTangent`.

Fix any standard parabolic family, an index with parabolic $P$ and inclusion
$\pi:P\to G$, and an Iwasawa decomposition relative to $K$ as in
`IsIwasawaCompact`. Let $H$ be the associated height. For every $v$ in the
real character dual of $P$ mapping to zero in that of $G$, some real linear
form $\ell$ on the former dual satisfies `HasSplitHeightGradient` with $v$
and the same flows. Explicitly, there is a path $a(t)$ in the positive split
component of $P$ with character logarithm $tv$. For all adelic $g$ and all
smooth complex functions $\varphi$ invariant on the left by the parabolic
quotient subgroup,
$$
\sum_i \left.\frac{d}{dt}\ell(H(g c_i(t)))\right|_{t=0}
       \left.\frac{d}{dt}\varphi(g c_i(t))\right|_{t=0}
= \left.\frac{d}{dt}\varphi(\pi(a(t))g)\right|_{t=0}.
$$
Here the flows have trivial finite component.

The statement arises in the proper-Levi estimates for the discrete trace.
Its geometric basis is the contraction of the inverse trace form against
the two differentials. After Iwasawa decomposition, the height differential
kills the compact directions and both differentials kill the unipotent
radical. The Levi height functional dual to the split velocity gives the
remaining derivative. The zero ambient logarithm allows projection of the
frame to the norm-one directions.
