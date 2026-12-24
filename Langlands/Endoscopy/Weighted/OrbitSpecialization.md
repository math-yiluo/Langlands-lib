# Simultaneous specialization of two normalized orbit vectors

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.3(1)–(2), pp. 189–191, compare two polynomial normalizations of the same
orbit vector where both are nonzero at the identity. Their argument uses
Arthur, *The local behaviour of weighted orbital integrals*, §3, (3.2),
(3.8), and §4, Corollary 4.3. `OrbitSpecializationStatement` gives a
sufficient criterion for [the common vector](RootOrders.md) in one affine
coordinate system. It uses the bounds and the wall denominators of
[ExtremalHeights](ExtremalHeights.md). The common parametrization and the
bounds are hypotheses.

## Vector extension

Work over a nontrivially normed ultrametric field $F$. Let $T$ be a dense
subset of a split torus with coordinates $b$. Let $w(b,x)$ have finitely
many components and let $x$ run over an affine space. `WallNumerator`
requires that, near one on $T$, uniformly for all $x$,
$$
  f_k(b,x)=u(b)\prod_i (β_i(b)-1) w_k(b,x).
$$
The characters $β_i$ are primitive, may repeat and avoid one on $T$.
The factor $u$ is continuous at one with $u(1)\ne 0$. The numerators are
in `TorusCancellation.space`, Laurent polynomial in $b$ with polynomial
degree in $x$ at most $D$. In `OrbitBounds`, the norm of $w$ is bounded
near one on $T$ for each $x$ in an open set, with a strictly positive
lower bound at some point of this set. The bounds and neighborhoods may
depend on $x$.

Under these assumptions there are functions $g_k$ in the same space with
$g(b,x)=u(b)w(b,x)$ near one on $T$ for all $x$, and some $g_k(1,x)\ne 0$.
Indeed a bound on the vector gives a bound on each numerator by a constant
times the norm of the product of remaining wall equations. The inequality
extends from $T$ by continuity. A numerator therefore vanishes along each
remaining wall near one for each $x$ in the open set. Apply
[wall division](TorusCancellation.md) one factor at a time. The lower bound
prevents the final vector from vanishing at the specified point over one.

## Two normalizations

Suppose `WallNumerator` holds for $w$ and `OrbitBounds` holds separately
for $Qw$ and $Q'w$, with $Q,Q'$ the `rootOrderProduct` functions of the
two lists. The symmetric factors are Laurent polynomials in $b$, so the
same denominators work for the two normalized vectors. The preceding
extension gives $g$ and $g'$ with respective specializations nonzero
somewhere. Their open sets of bounds need not intersect. At one choose a
nonzero polynomial coordinate of each vector. Their product is nonzero
and hence admits a nonzero evaluation at some common $x$ over the infinite
field $F$. With that $x$ fixed, the continuous functions $g(\cdot,x)$ and
$g'(\cdot,x)$ give `CommonOrbitVector`, using $u(b)w(b,x)$ as the generic
vector. This step needs no coprimality condition on the powers of the
characters.
