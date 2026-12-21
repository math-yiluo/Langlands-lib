# Finite rational orbit support

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1 (p. 119), I.5.4 (pp. 129–130) and I.5.6 (pp. 131–133) impose a
finite rational conjugacy support condition on distributions factoring
through the orbital quotient. In an auxiliary space the condition is read
downstairs.

For a raw test $f$ with function `fn f` on $X$ and a projection $\pi:X\to Y$,
`onSet fn π O` consists of the forms on the quotient that kill the class of
every such test vanishing on $\pi^{-1}(O)$. `FiniteOrbits B O` says that $O$
is contained in the union of the rational conjugacy classes of finitely many
points of the twisted space $B$. `geom` consists of forms in `onSet` for
some such $O$. This is a subspace by taking unions. One could equivalently
use the entire union of classes in the support condition, by `onSet_mono`.

`sourceGeom` applies this construction with the identity projection to the
character-weighted source quotient. `stableGeom` uses the stable quotient,
the inverse-central-character tests and the auxiliary projection. This
allows tests with compact support modulo the center.

Suppose the parameter on $X$ is $p\circ\pi$ for a map $p:Y\to T$.
`supported_eq_onSet` identifies [support over a set](Localization.md) $S$
with the support condition for $p^{-1}(S)$. If that preimage has finite
orbit support then `supported_le_geom` applies. `finiteOrbits_preimage`
reduces this hypothesis for finite $S$ to the individual fibers. In the
other direction, an invariant $p$ takes only finitely many values on any
finite union of orbits. This gives `geom_has_finite_support` and in particular
`sourceGeom_support`.

With both hypotheses, for a zero-dimensional Hausdorff parameter space,
`geom_eq_iSup` identifies the geometric distributions with the sum of the
local duals over all parameters. It uses the finite support comparison of
`Localization` in one direction and its singleton case in the other.
Finiteness of rational orbits in a given fiber remains a geometric input.
