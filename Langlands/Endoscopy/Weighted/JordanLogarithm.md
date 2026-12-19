# The logarithm in the connected twisted centralizer

Waldspurger writes a compact twisted element as $\delta=\exp(X)\eta$ in
*À propos du lemme fondamental pondéré tordu*, §4.2, p. 142. In that
expression $X$ belongs to the Lie algebra of the connected centralizer of
$\eta$. This statement isolates the passage from the group factors to
that Lie algebra. It also gives the pointwise stabilizer calculation in
that centralizer used in §4.4, p. 145.

Let $G$ be connected reductive over a characteristic-zero nonarchimedean
local field $F$ with `WaldspurgerGroupBound F G`. Use a twisted space of
$G(F)$ with a realization $(i,j)$ and a topological Jordan decomposition
$\delta=g\xi$ as in `IsTwistedJordan`. Suppose $\alpha$ is an algebraic
automorphism of $G$ inducing the action of $\xi$ on $G(F)$.

Every exponent annihilating $j(\xi)$ also annihilates $\alpha$. The
neutral component of the fixed group exists. For every representative
$k:D\to G$ of this component the statement asserts the following.

* The group $D$ is connected reductive and satisfies the same form of
  prime bound. The morphism $k$ is a closed subgroup inclusion. On
  rational points it is a closed embedding into $G(F)$ with image in
  the centralizer of $\xi$.
* There is a unique `IsSubgroupLog k g` element $Y$. This means $Y$ is
  topologically nilpotent in $\operatorname{Lie}(D)(F)$ and its matrix
  exponential in $D(F)$ maps to $g$. The differential of $k$ sends it
  to a topologically nilpotent element whose exponential is $g$ in $G(F)$.
* The stabilizer of $Y$ under `rationalAdjointAction D`, the adjoint
  action on the dual-number kernel, is exactly the inverse image under
  $k$ of the centralizer of $\delta$ on rational points.

The last assertion compares subgroups of $D(F)$ and does not require
regularity. Its formulation leaves open the comparison with the neutral
component of the algebraic stabilizer of $\delta$.
