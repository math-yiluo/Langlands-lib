# Pointwise control from a spherical integral

`Langlands.RealReductive.XiLocalization` develops auxiliary estimates for the
nilradical bound in `ConstantTermXiEstimate`. They are derived from the spherical
product formula, inversion symmetry and weighted square integrability.

## Localization

Let $H$ have a two-sided Haar measure $\mu$, and let $\pi:H\to G$ be a continuous
homomorphism into a linear real reductive group with maximal compact subgroup $K$.
The lemma `spherical` uses a measurable $F:H\to[0,\infty]$. Assume that each $k\in K$
has a lift under which $F$ is right invariant, and that on each compact set of
translators $b$ one has $F(x)\le C F(bx)$ uniformly in $x$.
If $I=\int_H F(z)\Xi_d(\pi z)\,d\mu(z)$ is finite, then $F(x)\le C'\Xi_d(\pi x)$
for every $x$.

Indeed, `localize` bounds $F(x)$ by a constant times
$\int_H F(z)W(zx^{-1})\,d\mu(z)$ for a continuous real kernel $W$ positive at
one, taking its positive part in the integral. Choose a compact neighborhood of
one on which $W>W(1)/2$. Integrate the translation comparison there and set
$z=bx$. This neighborhood has positive finite measure.

For $W=\Xi_d\circ\pi$, right translation by a lift of $k$ inserts $k$ between
$\pi z$ and $(\pi x)^{-1}$ in the integral without changing its value. Average
in $k$ with Haar probability measure. Tonelli and
`integral_sphericalXi_mul_compact_mul` give exactly $I\Xi_d(\pi x)$ by
`sphericalXi_inv`. The lifted elements are used one at a time, so no measurable
choice of lifts is needed.

## Weighted integrals

`weight` is $W_{d,s}(g)=\Xi_d(g)(1+\sigma(g))^{-s}$. It is continuous, positive,
bi-invariant under $K$, and invariant under inversion. The length identities
follow from polar decomposition. For $s\ge0$, `weight_compare` proves the left
translation comparison by applying the logarithmic increment bound to inverses
and using the compact translation bound for $1+\sigma$.

For coordinates $D$ write $w_D$ for their Iwasawa weight. On the zero group,
`average` allows one to average $w_D(jx)$ in the integral of $W_{d,s}(x)w_D(x)$
over any continuous compact family $j$ in $K$ with probability measure. This
uses left invariance of Haar measure, left compact invariance of $W_{d,s}$ and
Tonelli. Averaging over $K$ gives $\Xi_D(x)$. By `xiSquareWeightIntegrable`,
choose a common nonnegative exponent above both thresholds for $d,D$.
Then `mixed` bounds the product by the sum of the two squares with the same
nonnegative weight. Thus `finite_ambient` gets a finite integral of
$W_{d,s}w_D$ even for independent choices of the two coordinate systems.
