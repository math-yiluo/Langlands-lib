# Integral parameters with an open approximation condition

Let \(F\) be a number field and \(S\) a finite set of finite places.
Suppose an affine scheme \(X/F\) is identified with the generic fibre of
an affine scheme \(Y\) locally of finite type over the \(S\)-integers.
Assume that \(Y\) has a point over the completed integers at each
\(v\notin S\). Suppose also that a condition \(D_v\) on \(X(F_v)\)
can be satisfied in every nonempty open subset.

`Langlands.Global.UniformlyIntegralPoints.exists_parameters` chooses
\(t_v\in X(F_v)\) satisfying \(D_v\) for all \(v\notin S\) such that for
each \(a\in F[X]\), \(a(t_v)\) is integral at almost all \(v\).
The choices are simultaneous for all functions. The finite set of
exceptions may depend on \(a\). This gives the parameter condition for
[comparing component levels](ParametricLevels.md). For example, one can
use the predicate of being algebraic over \(F\) if its local density has
been established.

## Proof

`restriction` uses the first projection of the base change and the
chosen identification to send a function on \(Y\) to one on \(X\).
These functions generate \(F[X]\) over \(F\) by
[affine base change](../../AlgebraicGeometry/PointTopology/AffineBaseChangeGeneration.md).
The lemma `of_generators` propagates the uniform integrality condition
from any generating set by induction on algebra expressions. For a
constant it uses integrality of the diagonal finite adele almost
everywhere.

The set `parameterSet S e v` imposes integrality of the restrictions of
the [finite test set](../../AlgebraicGeometry/PointTopology/IntegralPointCriterion.md)
of \(Y\). It is open since each evaluation is continuous and the ring of
integers is open. For \(v\notin S\), evaluation of a restricted function
agrees with evaluation on the corresponding \(F_v\)-point of \(Y\).
Using the canonical inclusion of the \(S\)-integers into the
[completed integers](../../Global/CanonicalIntegralModelCompletions.md),
the test therefore characterizes points extending to the local integers.
This proves nonemptiness under the integral point hypothesis, and it gives
integrality for every restricted function on the entire set. Applying
`of_generators` proves `uniform_parameterSet`. We can now choose the
points satisfying \(D_v\) inside these sets.
