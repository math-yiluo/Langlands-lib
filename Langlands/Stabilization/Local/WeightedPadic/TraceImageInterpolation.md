# Simultaneous interpolation on a tempered quotient

The construction `TraceImage.phaseCoefficients` extracts coefficients in
the height characters of an imaginary torus. The accompanying theorem
`TraceImage.interpolate` gives the residual step in the realization problem
of `UniformTraceImageStatement`. Assume `IdentityInductionStatement`,
`CuspidalSeparationStatement` and `EllipticFinitenessStatement` of
`TraceImageDescent`. For an admissible source $M$ in characteristic zero,
let $a$ be a `Good` form on distributions which kills `proper M`. For each
compact open $K$ there is a test $f$ annihilating `proper M` such that
$x(f)=a(x)$ for every $x$ in `visible M K`.

The argument is internal to the rational distribution formulation. It adapts
the finite twist interpolation idea of
`Langlands.BaseChange.TwistedCharacter.FiniteTwistInterpolation` to unitary
parameters and a subspace of tests constrained by proper induction.

## Coefficients and a weight

Write $\Gamma$ for the height lattice, $T$ for its imaginary torus and
$e_y(s)$ for `phase y s`. Define the coefficient map on all functions on $T$
by taking the algebraic `LinearMap.leftInverse` of the synthesis map
$$
  (\Gamma\to_0\mathbb C)\longrightarrow (T\to\mathbb C),\qquad
  c\longmapsto\sum_y c_y e_y .
$$
For a full lattice the characters are distinct by Haar orthogonality in
`Spectral.integral_phase`, applied to $e_{x-y}$. The linear independence of
monoid characters, applied to the multiplicative copy of $T$, makes synthesis
injective. Thus the map recovers every polynomial's finitely supported
coefficients. No property of its values on other functions is needed.

Let $D_s x$ denote precomposition of a distribution $x$ by multiplication
of tests by $e_{H(\cdot)}(s)$, using the height $H$ in these coordinates.
`imaginaryTrace_eq_heightMultiply` identifies $D_s$ on a tempered trace with
`traceAt`. Write $q_x(t)=a(D_t x)$. Given a weight $p$ on $\Gamma$, put
$$
 x_{p,y}(f)=x\big(p(H(\cdot)-y)f\big).
$$
If $p(z)=e_z(s)$, then $q_{x_{p,y}}(t)=e_{-y}(s)q_x(s+t)$.
For a polynomial $q_x$, its coefficient at $y$ is unchanged in this formula.
Linearity in $p$ proves that for any finite linear combination of these
weights the new coefficient equals $p(0)$ times the original one.

## Matching one height

Choose the finitely many ordinary irreducible tempered data $\tau_i$ and the
weight from elliptic finiteness. Use the space $W$ from cuspidal separation.
On the span of the untwisted traces $x_i$ of $\tau_i$, each $q_x$ is
polynomial by identity induction and linearity. Fix $y$. Suppose
$x(1_{H=y} f)=0$ for all $f\in W$. When $p(t-y)\ne0$, a central element $z$
of height $t-y$ preserves the traces $x_i$ under left translation. Translate
by $z^{-1}$ to move the slice at $t$ to $y$. Stability of $W$ and invariance
of $x$ give $x(1_{H=t} f)=0$. The finite height expansion for each test now
gives $x_{p,y}(f)=0$ throughout $W$.

Each $D_s x_{p,y}$ belongs to `traceSpan` by expanding the weight and using
$D_sD_t=D_{t+s}$. It vanishes on $W$ by stability under height multipliers,
so separation puts it in `proper M`. Consequently $q_{x_{p,y}}=0$. Since
$p(0)=1$, the original coefficient at $y$ vanishes too.

Thus taking the coefficient at $y$ factors through restriction of $x$ to
height-$y$ slices of $W$. Lean uses the description of the range of a dual
map as the annihilator of the kernel. The span of the finitely many restricted
traces is finite dimensional, so its dual is reached by evaluation on $W$
via `LinearMap.flip_surjective_iff₁`. This gives one $f_y\in W$ realizing all
the coefficients at $y$ on its height-$y$ slice.

## Synthesis

Sum $1_{H=y} f_y$ over the union of the coefficient supports for the $x_i$.
The sum lies in $W$. Evaluation by $D_s x_i$ multiplies the $y$-term by
$e_y(s)$, so reconstruction gives $q_{x_i}(s)$ for all $i,s$. Both the
constructed test and $a$ vanish on the proper part. The spanning containment
in elliptic finiteness therefore gives agreement on `visible M K`.
