# The diagonal character on local rational classes

Fix a finite diagonal lift $U$ and denote its root datum action by $m$.
The inducing point $\kappa$ is fixed by the endoscopic action and is
trivial on each coroot in $S$ by the root condition. Thus $\kappa^{-1}$
also belongs to the fixed endoscopic centre. `classCharacter` is the
complex additive character on the kernel of `globalDegree` obtained
from this inverse point via `fineCenter`. The choice of inverse agrees
with `RootInduction.inverseValue` for the local class weights.

`classCharacter_project` computes the value at the projection of a
cocharacter $y$ of degree zero. Restriction to the kernel preserves
the value of the character on the full quotient, so the result is
$\kappa^{-1}(y)$. For a chart whose weight actions lie in the image
of $m$, `localClass` applies the ordinary chart transport using the
identification of the degree kernel with the torsion of $Y_m$.
`eval_localClass` then expresses any weight evaluated in this chart
by `inverseValue` as `classCharacter` of the transported class.

At the distinguished place assume the ambient Weyl order is a unit.
`distinguished_action` uses the actual local restriction to the splitting
field of $U$. The conjugate toral chart at the local vector has the
restricted action, by uniqueness of the action on a regular lift.
If the section represents the specified parameter, the local vector
lies over its endoscopic orbit. The `IsCharacter` condition supplies
a chart there and its evaluation formula. `distinguishedClass` chooses
such a chart and `eval_distinguishedClass` gives the comparison for
every rational class.
