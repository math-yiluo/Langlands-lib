# The outside coefficient in the second key hypothesis

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed p. 1240, the last step following (1) uses a
finite sum of products of stable orbital integrals away from the
level. The point in X.3.5, p. 1165, belongs to each of the prescribed
outside hyperspecial cosets.

Write \(V\) for the finite places of the level, with every infinite
place understood to be inside the level. A `Class V` fixes a quasi-split
group with inner twist and trivial character, a rational strongly
regular point \(\delta\), and stable source measures on its local
charts outside \(V\). The chart and point equations use scalar extension
to the given completion. The `Level` at \(v\) retains the pinned
integral model, the two-sided unit and the pinning correction in
`Conventions.mwHyperspecial`. In this chart the unit is the indicator
of \(K_v u_v\), compact and open by right translation.

`Class.factor` evaluates the stable row on this unit. `Class.volume`
is the sum of discriminant-normalized quotient volumes over the
rational representatives. Assume `UnitMass.Statement` and
`Weighted.SourceStabilityLaws`. The measure normalization
`Class.Restricted` requires that these real volumes equal one at all
but finitely many places. Under this assumption the product
\[
  \prod_{v\notin V} SI(\delta_v,1_{K_v u_v})
\]
converges to `Class.outside`, the complex image of the nonnegative
real product `Class.mass`. Strict positivity is equivalent to every
outside stable class meeting its coset. Membership of the actual
localized point in each coset suffices.

The last assertion allows the groups and points to vary over a finite
index set. With nonnegative real weights the sum is nonzero as soon as
one integral point has strictly positive weight. Taking all weights one
gives the coefficient displayed after (1). The statement treats the
sign of that coefficient independently of the construction of the
finite set of pairs, the normalization at almost all places and the
trace formula giving the vanishing identity.
