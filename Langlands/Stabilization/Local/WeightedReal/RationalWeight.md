# Rational normalized operators and the continued weight

`RationalWeightStatement` gives an operator estimate for the compact type
weights of `ContinuedWeightStatement`. It is a derived step toward the
uniform decay bound in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. I, V.1.2, pp. 470–471. The estimate separates the
normalized operators from the scalar factors of the canonical normalization.

Use a root set $R$, a Levi space $a$, roots $A\subset R$ with nonzero
restriction to $a$, opposite pairs $r_\alpha,s_\alpha$ as in
`IsOppositePair`, and a regular direction $\xi$ in the real coordinates
on the imaginary dual. Write $v_\alpha$ for the restricted root and
$q_\alpha$ for the regularized `axisRatio` of the two factors.
`HasHalfShiftBound` at $x$ with radius $\delta$ requires $q_\alpha$ to
be analytic and of modulus at most two at every point
\[
  i x(v_\alpha) + z i\xi(v_\alpha)/2,\qquad |z|\le\delta,\quad \alpha\in A.
\]
For any compact set of base points $x$, one $B>0$ gives this condition
on disks of radius $1/L$ for every $L\ge B$ and all those base points.
The factors and direction are fixed here. This includes singular base
points of the individual factors.

Next fix any $x$ and $L>0$ with the half-shift bound for $1/L$. Take a
finite dimensional complex Hilbert space $H$ and unitary chamber operators
$N_S(y):H\to K_S$ with `RankOneTransitions` and real analytic vector
orbits in $y$. Assume `HasRationalRay` for each chamber. This requires
$t\mapsto N_S(x+t\xi)$ to have a common denominator in operator space as in
`HasAxisDenominator`, with nonreal roots $p_j$ satisfying
$2\sum_j |p_j|^{-1}\le L$. The list can depend on the chamber. Then
\[
 \|\operatorname{continuedWeight}(x)\|
 \le L^{d}\sum_{S\in\mathcal P(a)} |\theta_S(\xi)^{-1}|\,2^{|A|} e^2,
 \qquad d=\dim_{\mathbb R}\operatorname{relativeSpace}(R,a).
\]
The denominator estimate of `RationalCircleStatement` applies directly
to each unitary family. Composing with the inverse at the base point costs
at most one in norm. The remaining factors are controlled by the half-shift
condition, so `ChamberCircleStatement` gives the displayed bound.

For example, if a common choice $L=L_0 c^m$ works for a block with shifted
compact Casimir eigenvalue $c\ge1$, the power of $c$ is $md$, as needed for
the polynomial block estimate in `InducedDecayStatement`. Rationality,
uniform control of denominator roots and growth of the scalar threshold
as the base point or inducing data vary beyond a fixed compact family
are separate questions.
