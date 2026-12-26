# The graded Arthur product over crossed directions

This module derives the scalar laws of `RootBases.integralSystem` from
`WallSpectrum` and a finite root arrangement. For labels $i,j$ let
$C(i,j)=P_i\setminus P_j$ where $P_i$ consists of the positive directions
of $i$ in common coordinates. A direction records a whole ray, so different
multiples of a root can contribute different grades in one `WallSpectrum`.

`RootSpectrum` gives an evaluation vector $H_\alpha\ne 0$ and a graded
Weil presentation $D_\alpha$ for each direction. Opposite directions have
opposite evaluation vectors and dual presentations. `ofPositive` constructs
these data from the values on the positive rays of the original chamber.
The double dual identity follows termwise from the real and complex blocks.
The graded data for $\alpha$ describe the multiplier **for crossing** from
positive to negative on that ray. Identifying its grades, signs and argument
with a particular adjoint parameter is separate from these product laws.

`RootSpectrum.multiplier` at a source parameter $t$ is

$$
  \prod_{\alpha\in C(i,j)} D_\alpha.\mathrm{forward}
    \bigl(t(i.\mathrm{split}^{-1}H_\alpha)\bigr).
$$

Evaluation is surjective because each transported vector is nonzero.
`isMeromorphicOn_wall_prod` gives meromorphy with the intersection of the
individual analytic loci as domain. This domain contains the imaginary
parameters by `WallSpectrum.forward_analytic`.

If $P_i\cap P_k\subseteq P_j$, the sets $C(i,j)$ and $C(j,k)$ form a
disjoint partition of $C(i,k)$. For the inclusion $C(j,k)\subseteq C(i,k)$,
apply the chamber condition to the opposite direction. Transport by the
ratio lift preserves the argument of each factor. This proves `scalar_mul`
pointwise. Equal chambers have empty product. For a single crossing the
outgoing and returning products are singletons, giving `forward` and
`backward` in the same coordinate by duality. Hence `integralSystem` needs
only the single-wall inverse condition in addition to the root data,
nonzero volume scale and irreducible unitary inducing representation.
