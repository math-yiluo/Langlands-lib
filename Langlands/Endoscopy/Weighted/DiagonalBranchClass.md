# The class character at an auxiliary branch

Let $P$ be a branch of a diagonal model and use the map $f$ from its local
quotient obtained by composing the branch deck action with the twisting
homomorphism. Suppose the tuple is a system of sections for the jet and the
basic invariant values at $P$ represent a regular parameter $b$. Take a
normalized decomposed place $X$ for $f$.

`branchClass` sends the rational classes for the original Levi over the
image of $b$ to the kernel of the global degree map. It uses the regular
vector of a chosen `BranchLift` and an ordinary chart supplied at that
vector by `X.isCharacter`. The prime hypothesis on the Weyl order gives
invertibility over the local separable closure, so the orbit lemma applies.

For this chart, `BranchLift.originalAction` enlarges the endoscopic root
set to the original Levi. The twist condition ensures that the restricted
weight action satisfies the required Weyl coset condition there.
`BranchLift.actsThrough` identifies the chart action with this action by
uniqueness at a regular vector. This places it in the global monodromy image
and permits the use of `localClass`.

Finally `eval_branchClass` uses the evaluation part of `X.isCharacter`
in that chart. By `eval_localClass` the local class weight equals the
value of the single global character of the inverse inducing point on
the transported class. The argument applies on both affine charts.
