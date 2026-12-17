# Smooth kernels for products of complex trace tests

Let $K$ be totally complex, $C$ trace cover data of rank $r+1$, and
$M=\mathrm{GL}_{r+1}(K_\infty)$. Write $a_v$ for the coordinate of $a\in M$
at $v$. In the split coordinates of `KPArchRadial.ComplexPlace.splitEquiv`
let $s_v(x)$ have coordinates $(1,x)$. The homomorphism
`archProductSection` sends $a$ to the assembly of the $s_v(a_v)$.
`continuous_archProductSection` and `projection_archProductSection` show
that this is a continuous lift of the infinite inclusion. For continuity,
use the local lifting theorem and openness of the power map at one in
complex matrix coordinates, then continuity of assembly. The projection
identity follows by evaluation at each place.

Suppose the ordinary tests $f_v$ have compact support at all infinite
places and satisfy `kpTraceLinearArchSmooth`. Suppose each covering test
$u_v$ there satisfies `kpTraceInputAt`, including smoothness, continuity,
compact support and transformation by the inverse coefficient character.
Then `archProduct` gives smooth compact kernels on $M$ with values

$$
 g(a)=\prod_{v\mid\infty}f_v(a_v),\qquad
 h(a)=\prod_{v\mid\infty}u_v(s_v(a_v)).
$$

The kernel $h$ satisfies `ArchBlockPullback` for `archProductSection` and
$u$, as required by `realizedArchBlock`.

## Proof

For `smooth_archTestLift`, write $j$ for the homomorphism from the
archimedean matrix coordinates to a local cover given by evaluation and
$s_v$. Near any $x$, use the smooth slice for $u_v$ at $j(x)$.
Continuity puts $j(x^{-1}y)$ in the slice neighbourhood for $y$ close to
$x$. Thus $u_v(j(y))$ agrees locally with a smooth function of $x^{-1}y$.
The support of the restriction along $s_v$ lies in the projection of the
compact local support. `exists_archProductKernel` takes the finite product
of smooth functions and uses the homeomorphism `infiniteCoordinates` to
transport compact support from the product of local groups.

To verify the pullback, reindex the product on the archimedean subset by
infinite places. By `kpArchTensor_assembly` this product is the tensor
evaluated on the assembled point. If the point differs from the section by
a coefficient $z$, `kpArchTensor_coefficient` contributes precisely
$\varepsilon(z)^{-1}$, which cancels the factor in the pullback condition.

`HasArchPowerFactors.kernels` specializes the result to the radial powers
of `KPArchPowerFactors`. The linear kernel equals `archLinearPower`. On
the section, `coverTest` has phase one. Thus the second kernel is the
product of the complex target convolution powers indexed by $j$ (each has
$j+1$ factors), each multiplied by $((n^{r+1})^{-1})^j$.
