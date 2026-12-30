# A chart transverse to the inner automorphism orbit

`CartanSaturation.chart` proves [`ChartStatement`](CartanSaturationChart.md).
Its specialization `CartanSaturation.sliceChart` proves
[`SliceChartStatement`](CartanSliceChart.md). Let $L$ be a finite dimensional
Lie algebra over a characteristic-zero nonarchimedean local field $F$. Give
$L$ the sup norm in a basis, inducing the given module topology. Write
$\operatorname{sat}(B)$ for the saturation of a set under Lie automorphisms
fixing the centre pointwise.

## Small exponentials

Put $b(x)=\operatorname{ad}x$ and $D=b(x)$. The derivation identity implies
$b(Dy)=D b(y)-b(y)D$. On the space of endomorphisms let $l$ and $r$ denote
left and right multiplication by $D$. They commute. For $x$ sufficiently
small, $D,l,r,l-r$ lie in the respective balls of convergence of the
exponential series, by `exponentialPositiveRadius` and continuity. Applying
the preceding identity to powers and summing (`exp_intertwine`) gives

$$
b(\exp(D)y)=\exp(l-r)b(y).
$$

Since $\exp(l)=\exp(r)\exp(l-r)$, the formulas for the exponentials of
left and right multiplication (`exp_mul_action`) yield
$\exp(D)b(y)=b(\exp(D)y)\exp(D)$. Applying both sides to a vector proves
preservation of the bracket. The exponential is invertible and fixes every
vector killed by $D$, in particular every central vector. This proves
`exp_bracket` and supplies a Lie automorphism. Both it and its inverse
preserve every saturation by composition (`sat_map_iff`).

## The transverse coordinates

Fix $z\in L$, let $R$ be any subspace of $[z,L]$, and let $W$ complement
$R$ in $L$. Take a linear section of $\operatorname{ad}z:L\to [z,L]$ and
denote the restriction of its negative to $R$ by $j$, so
$[j(r),z]=r$. The map used in `transverse` is

$$
\Phi(r,w)=\exp(\operatorname{ad}(j(r)))(z+w).
$$

Its strict derivative at zero is $(r,w)\mapsto w+r$, by
`WeylExpChart.hasStrictFDerivAt_exp_comp` and the derivative of evaluation.
This is an isomorphism $S:R\times W\to L$. Therefore $\Phi$ takes
neighbourhoods of zero to neighbourhoods of $z$.

Let $\tau$ be additive Haar measure on $R$ and $\sigma$ the prescribed one
on $W$. On a sufficiently small closed ball $A\times V$ about zero in the
product norm, `Analysis.local_map_restrict_eq_of_hasStrictFDerivAt` gives
injectivity and identifies the pushforward of the restricted product measure
with the restriction of $S_*(\tau\otimes\sigma)$ to the image. The ball can
be chosen within a region of continuity, with $V$ in the prescribed
neighbourhood and $j(A)$ in the region of small exponentials. Its factors
are compact and open.

The chart restricted to this compact ball is a closed embedding, hence a
measurable embedding. Passing to the subtype of the ball in `compact_map`
therefore gives the pushforward formula on arbitrary subsets, including
sets for which no measurability has been established. By Haar uniqueness,
$\mu=c_0 S_*(\tau\otimes\sigma)$ for a finite $c_0>0$. Thus `chart_boxes`
gives $\mu(\Phi(Q))=c_0(\tau\otimes\sigma)(Q)$ for every $Q\subseteq A\times V$.

## Comparison of volumes

For compact $D\subseteq V$ take $K=\Phi(A\times D)$. This set is compact,
lies in $\operatorname{sat}(z+D)$ and is a neighbourhood of $z$ when $D$ is
a neighbourhood of zero. Invariance of saturation gives

$$
K\cap\operatorname{sat}(B)=
\Phi\bigl(A\times\{w\in D\mid z+w\in\operatorname{sat}(B)\}\bigr).
$$

The product measure of a rectangle is the product of the two outer measures.
Consequently the comparison constant is $c_0\tau(A)$, finite and positive
because $A$ is a compact neighbourhood. The same constant works for all
$D$ and $B$. Applying this to the image in $L$ of each regular parameter set
in $T$ proves the volume clause. Taking $R=[z,L]$ gives the comparison
in `SliceChartStatement`.

## Openness

If $y$ lies in a regular parameter set $B\subseteq T$, its positive
half-discriminant makes $[y,L]$ complementary to $\ker(\operatorname{ad}y)=T$
by `WeylLinear.isCompl_ker_range`. Apply the chart with $z=y$, $R=[y,L]$
and $W=T$, choosing $V$ so that $y+V\subseteq B$. With $D=V$ the resulting
$K$ is a neighbourhood of $y$ contained in the saturation of $B$. Every
centre-fixing Lie automorphism is a homeomorphism and preserves that
saturation, giving the neighbourhood property at each of its points.
