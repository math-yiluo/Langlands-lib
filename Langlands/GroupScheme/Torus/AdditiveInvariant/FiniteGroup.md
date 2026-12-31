# Vanishing on finite integral representations

`Additive.finiteGroup` proves the vanishing needed for finite cokernels of
character maps in `TorusAdditiveInvariantStatement`. Let $G$ be finite and
let $a$ take values in a rational vector space $V$. Assume $a$ is additive
on short exact sequences of $\mathbb Z[G]$-modules finitely generated as
abelian groups. The conclusion is $a(M)=0$ whenever $M$ is finite as a set.

## Reduction to cyclic subgroups

For a representation $X$ over a commutative coefficient ring, `underlying`
retains the action on its additive group and `view` takes the value of $a$
on the resulting integral group-ring module. `integralMap` turns an
equivariant additive map into a group-ring linear map. The forgetful functor
to modules preserves exactness, so `Additive.view_exact` gives additivity
when the middle term is finitely generated over $\mathbb Z$.

For a subgroup $H$, `coindValue` evaluates $a$ on coinduction from $H$ to
$G$. This is additive by `Additive.coind`. Indeed, coinduction preserves short
exact sequences here, and the underlying coinduced module is a submodule of
the functions on the finite set $G$. Thus finite generation over $\mathbb Z$
is preserved. `coindEquiv` identifies the integral representation underlying
coinduction with coinduction of the integral representation by applying the
identification to each function value.

If $H$ is cyclic, $\mathbb Z[H]$ is commutative and finite free over
$\mathbb Z$. The result `Additive.commutative` applied to `coindValue` kills
all finite $H$-modules. Since induction and coinduction are isomorphic at
finite index, `Additive.cyclic` gives vanishing on representations induced
from such modules.

## Reduction to prime fields

For a prime $p$, `Additive.modular` applies
`Langlands.FiniteRep.modularArtinInduction` over $\mathbb F_p$. For each
rational linear functional $\varphi$ on $V$, use the real-valued function
$X\mapsto\varphi(a(X))$ via the inclusion $\mathbb Q\hookrightarrow\mathbb R$.
Finite-dimensional representations over this field are finite as sets.
The preceding results give additivity and vanishing on the induced
representations required by modular Artin induction, including those from
cyclic subgroups of order prime to $p$. Hence the function vanishes on every
finite-dimensional representation. Rational linear functionals separate
points, giving the assertion in $V$.

For a finite simple $\mathbb Z[G]$-module $M$, choose a prime divisor $p$ of
its cardinality. Cauchy's theorem gives an element of order $p$. It generates
$M$ as a module by simplicity, so $pM=0$. The action is therefore linear over
$\mathbb F_p$ (`zmodRep`). The comparison `moduleEquiv` recovers the original
group-ring action on forgetting these scalars. This proves `Additive.simple`.
Removing a simple quotient with `finite_step` and inducting on cardinality
proves the general case.
