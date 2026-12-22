# Exponentials and cocharacters from opposite additive subgroups

`AssociatedExponentialStatement` is the conjunction of four intermediate
statements for constructing the data in `AssociatedCocharacterDataStatement`.
They are internal formulations motivated by the upper and lower unipotents
in the two-dimensional special linear group. This module states them without
proof.

Throughout the four statements, $K$ is algebraically closed and $H$ is an
affine connected reductive group scheme over $K$. Write $p$ for `ringChar K`
and $\mathfrak h$ for the additive dual-number kernel of $H$ over $K$.

## From Lie vectors to curves

The first two statements assume $p>3$, `WaldspurgerGood N p` and
`splitRank H` at most $N$.

* `EigenvectorContractionStatement` says that if $D,X\in\mathfrak h$ satisfy
  $[D,X]=2X$, some cocharacter $\nu$ of $H$ has $X$ in its strictly positive
  Lie part `Geometry.Building.cocharacterPositiveLie ν`. This is the form
  needed for the opposite vector $Y$ of a triple with $[D,Y]=-2Y$,
  by applying the statement to $-D$ and $Y$.
* `AdjointExponentialExistenceStatement` says that for every $X$ in the
  strictly positive Lie part of some cocharacter, there is an
  `IsAdjointExponential X f`. This means that $f$ is an additive polynomial
  curve in $H$ and for each $a\in K$ one has
  $$
  \operatorname{Ad}(f(a)) =
  \sum_{i=0}^{p-1} \frac{a^i}{i!}(\operatorname{ad} X)^i
  \quad\text{in }\operatorname{End}_K(\mathfrak h).
  $$
  The condition prescribes the adjoint action. It includes no separate
  requirement on the derivative of $f$.

Here `IsPolynomialCurve f` means that a single point of $H(K[T])$ specializes
under $T\mapsto a$ to $f(a)$ for all $a\in K$. `IsAdditiveCurve f` further
requires $f(a+b)=f(a)f(b)$ on field points.

`RegularCurveAdRigidityStatement` assumes $p>3$ and imposes no rank bound.
Two polynomial curves in $H$ that agree at zero and have the same adjoint
action at every $a\in K$ agree everywhere. In particular this would give
uniqueness of the exponential above since additivity forces $f(0)=1$.
This form also allows comparison after conjugation.

## Comparing diagonal words

`WordParabolicComparisonStatement` imposes no extra characteristic or rank
condition. For two curves $f,g$ and a unit $t$ write
$$
w_g(t)=f(t)g(-t^{-1})f(t).
$$
This is `weylWord f g t`. For the usual upper and lower elementary
unipotents, the word is the antidiagonal matrix with entries $t,-t^{-1}$
in that order. Its product with $w_g(1)^{-1}$ is the diagonal matrix with
entries $t,t^{-1}$.

Write $\phi(t)$ for `cocharacterValue φ t`, evaluation of the group scheme
morphism $\phi:\mathbb G_m\to H$ at the point corresponding to $t$.
`IsWeylWordCocharacter f g φ` requires that both curves be additive
polynomial curves and that for every $t\in K^\times$ and $a\in K$
$$
\phi(t)=w_g(t)w_g(1)^{-1},\qquad
\phi(t)f(a)\phi(t)^{-1}=f(t^2a),\qquad
w_g(1)\phi(t)w_g(1)^{-1}=\phi(t)^{-1}.
$$
The comparison statement says that if $\phi$ satisfies these conditions for
$f,g$ and $\psi$ satisfies them for $f,g'$ with the same $f$, then there is
an $h\in P(\phi)(K)$ such that $\psi=\operatorname{Int}(h)\circ\phi$ as
cocharacters. Here $P(\phi)$ is `Dynamic.parabolic φ`.

The choice of a common first curve reflects the scaling condition on the
Lie vector. If its image is multiplied by a unit, one can rescale the
argument of the first curve by the inverse unit when comparing words.
The comparison statement itself concerns only curves and cocharacters.
