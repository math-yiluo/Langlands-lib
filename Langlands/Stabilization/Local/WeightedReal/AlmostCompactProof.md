# Proof of the cutoff presentation

`almostCompactPresentation` proves `AlmostCompactPresentationStatement` from
`Langlands.Stabilization.Local.WeightedReal.AlmostCompact`. The result is the
unnumbered product description and neighborhood criterion in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
V.1.2, printed pp. 468–469. The map uses the scalar normalization
$(Tf)_b(x)=b(H(x))f(x)$ with no integration, as in the statement module.

## Image and injectivity

`exists_height_cutoff` produces, for every point $a$ of the height manifold
$A$, a test $b\in D(A)$ with $b(a)=1$. Since $A$ is modeled on the
finite-dimensional space `V`, it is locally compact, so $a$ has a compact
neighborhood $K$. Mathlib's `exists_contMDiff_support_eq_eq_one_iff` gives a
smooth real function whose support is exactly the interior of $K$ and which
equals one exactly at $a$. The closure of its support lies in the closed set
$K$, so the support is compact. Composing with the inclusion
$\mathbb R\to\mathbb C$ gives the test.

For each $x$ choose such a test $b_x$ with $b_x(H(x))=1$. Evaluating
$(Tf)_{b_x}(x)$ recovers $f(x)$, proving `cutoffFamily_injective`. For
`range_cutoffFamily`, commutativity of multiplication first gives
compatibility of every $Tf$. Conversely, given a compatible family $\varphi$,
put $f(x)=\varphi_{b_x}(x)$. For every test $c$ the compatibility equation
gives
\[
 c(H(x))f(x)=b_x(H(x))\varphi_c(x)=\varphi_c(x).
\]
This proves at once that $f$ is almost compactly supported and $Tf=\varphi$.
The choices $b_x$ need no regularity as a family. No smoothness of $H$ is used.

## Topology

`continuous_test_eval` shows that evaluation at a point $p$ is continuous on
$D(X)$ with `testTopology`. The topology induced by evaluation at $p$ into
$\mathbb C$ is a real locally convex vector topology. Composing evaluation
with a chart extension `ManifoldTestFunction.ofOpenChartTest` gives
evaluation of a Euclidean test at the chart image of $p$ if $p$ lies in the
chart, and zero otherwise, which are continuous for Mathlib's test function
topology. So the induced topology belongs to the family whose infimum defines
`testTopology`, and is therefore coarser than it.

Each compatibility equation, for fixed $b$, $c$ and $x$, compares two
continuous functions on the product $D(X)^{D(A)}$: a coordinate projection,
then evaluation at $x$, then multiplication by a fixed scalar. It therefore
defines a closed set, and `isClosed_compatibleCutoffs` takes the intersection
over all $b$, $c$ and $x$.

The topology `almostCompactTopology` on the domain of $T$ is induced by $T$ by
construction, so $T$ is an inducing map. Injectivity, the range calculation
and closedness of the compatible families therefore give the closed
embedding. `mem_nhds_zero_almostCompact` pulls back the neighborhood filter of
the product at $T0=0$ and uses Mathlib's finite-coordinate description of the
product neighborhood filter (`Filter.mem_pi'` and `Filter.pi_mem_pi`) in both
directions.
