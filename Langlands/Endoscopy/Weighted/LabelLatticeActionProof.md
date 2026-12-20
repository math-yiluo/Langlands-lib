# Recovering the integral lattice action

`labelLatticeAction` assumes the tame operator, grading equivariance and
toral algorithm statements in `LabelLatticeActionStatement`.
Normality and surjectivity of restriction extend any realization
of $\tau$ to an absolute element $g$. Conversely, every absolute element
restricts to a realization of some tame operator.

Fix such a realization $\sigma$ with extension $g$. In the given chart
the action of $g$ has the form $a=w\rho(\pi_0\gamma)$, by compatibility
of the quotient maps. The chart equation gives $X(ax)=\sigma(X(x))$.
The lemma `fixed_label` lifts $w$ to the ambient Weyl group so that
`HasToralLabel.change` applies to the product. The changed point equals
$X$, so the uniqueness clause of `ToralAlgorithmStatement` for the
regular point $X$ gives `changeLabel a τ.onGrade l = l`.

For any $w$ satisfying this last equality, `inverse_label` rewrites it as
$$
 w^{-1}l=\operatorname{changeLabel}(\rho(\pi_0\gamma),\tau_*,l).
$$
The right side is independent of $w$. The first part of `labelFreeness`
shows that the list of $X$ detects all roots. Its last part, with the
invertibility of the Weyl order, makes $w \mapsto w^{-1}l$ injective on
the Levi Weyl group, so $w$ is unique. Consequently the fixed list test
characterizes the actual lattice action for every extension $g$.

By `tameInertiaCriterion`, precisely the operators with $\gamma=1$ arise
from inertia. For these operators the pinned factor is the identity.
Restricting to them in both directions gives the equality of the
inertia image with `labelInertia S l`. Taking the infimum of the rational
fixed spaces over the image gives the same submodule as taking it over
the inertia group. The mass formula follows from this equality and
`FieldFrame.card`. Finally `orbitLabel_of_algorithm` identifies any
orbit label of the point with the orbit of $l$. The representative
independence in `labelMassInvariant` gives the claimed mass on that orbit.
