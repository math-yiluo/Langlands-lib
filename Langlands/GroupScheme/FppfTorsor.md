# Fppf scheme torsors and their pullbacks

Let $G$ be a group scheme over $S$. An `FppfTorsor G` is an $S$-scheme $P$
with a left action of $G$ such that $P\to S$ is flat, locally of finite
presentation and surjective, and
\[
 G\times_S P \longrightarrow P\times_S P,\qquad (g,x)\longmapsto(gx,x)
\]
is an isomorphism. This definition concerns representable torsors with fppf
structure map. It places no affineness hypothesis on $G$. The groupoid
arrows are equivariant isomorphisms over $S$. The structure
`P.EquivariantMap Y` records a map to an arbitrary left $G$-scheme $Y$
with the equivariance equation on points of every test scheme.

## Internal construction

This packages the left action convention of `Langlands.GroupScheme.PresheafTorsor`
using Mathlib's `ModObj` in the slice `Over S`. The shear map above is
`ModObj.leftSMul`. Its invertibility gives `simplyTransitive` by
`ModObj.isIso_leftSMul_iff`. Thus any two points over the same test differ
by a unique left translate. The structure map itself gives a cover on
which the diagonal supplies a point. The alternative right action on points
is `P.actRight x g = g⁻¹ • x`. Its unit, product and naturality laws follow
from the left action laws, inversion and precomposition.

Evaluating pointwise equivariance on the two product projections gives the
internal `IsModHom` diagram. Inversion of an equivariant isomorphism
preserves equivariance by cancellation. Composition is ordinary composition
of isomorphisms.

For $b:T\to S$, `FppfTorsor.pullbackFunctor G b` carries the groupoid of
$G$-torsors to that of torsors under the base change of $G$. It uses
`Over.pullback b` on schemes and isomorphisms. The three conditions on the
structure map are stable under base change. The image action and preservation
of the shear isomorphism come from `Langlands.MonoidalActionMap`.
Naturality of the monoidal structure map carries the internal equivariance
diagram to its pullback. The functor laws follow from preservation of
identity and composition of isomorphisms.

Finally, if $G\to S$ is affine then `P.affine` proves that $P\to S$ is
affine. After pulling back along $P\to S$, the second projection from
$P\times_S P$ identifies via the shear with the second projection from
$G\times_S P$, which is affine by base change. The result follows by fppf
descent, using `SchemeFlatPropertyDescent.affine_descendsAlong_fpqc`
and Mathlib's passage from fpqc to fppf descent for properties Zariski local
on the target.
