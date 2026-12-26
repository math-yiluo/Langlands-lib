# Detecting an induced distribution by selected point integrals

This finite-dimensional argument is internal. It applies the local orbital
space of `OrbitalSupport` and the point integrals of `PointMeasures` to
induction by `ConstantTermRows`. It is motivated by the geometric
distributions of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.5.1, pp. 119–120 and the deformation on a Levi
in II.1.5, pp. 194–196. A coefficient prescribed for an induced distribution
may require a restriction on the orbits used to expand it.

## Selection inside a fiber

Let $y$ be a target class label. Given a set $U$ of distributions, `selected`
consists of the chosen point distributions $\tau_i$ in $U$ at relevant
points over $y$. Their span $W$ lies in the local geometric dual by
`PointMeasures.localize`. Assume the target label space is locally compact,
Hausdorff and totally disconnected. The orbit bound `fiberDimension`
implies that the local test quotient, hence also its dual and $W$, have
finite dimension.

Consequently a distribution belongs to $W$ precisely when it kills all
test classes annihilated by $W$. The coannihilator of a span can be tested
on the generators. For each selected generator, evaluation on a
Schwartz–Bruhat function is the value of the corresponding normalized
orbital integral. Surjectivity onto the test quotient proves the reverse
implication of `mem_span_selected_iff` from this test on functions.

## Constant terms

`Detected` for a source distribution $\gamma$ and a source label $x$ means
that $\gamma$ kills the constant term of each test whose selected integrals
over the image of $x$ vanish. For a chosen source point, `detected_value_iff`
expresses this using the integral of any function representing the constant
term. Applying the span criterion to the dual map proves `detected_iff`.
Extracting a finite sum from the span and choosing preimages then supplies
the actual point indices and complex coefficients in `expansion`. The sum
may be empty.

If the target character is unitary, $\gamma$ is local at $x$ and all
chosen values over the image of $x$ belong to $U$, localization of the
constant term and orbital spanning give `detected_of_all`. For a proper
selection, the vanishing condition must still be verified.
