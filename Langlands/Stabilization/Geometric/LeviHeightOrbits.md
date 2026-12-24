# Families of orbit integrals at fixed local heights

To evaluate the products of Arthur, *A stable trace formula III*, §3,
pp. 39–41, one can vary the local arguments independently when their
individual heights, modulo the central directions, are fixed.
`HeightOrbits` records this situation on one component of the Levi.
Start with a base point on the central height domain and at each place
choose lifts indexed by $X_w$, each having the same projected height as
the corresponding base coordinate. Equip the lifts with local quotient
measures and nonzero complex normalization factors $b_w$.

`mem_domain` adds the projected local heights. The sum equals that for
the base point and hence vanishes. This uses the identification of the
domain on the chosen component, with all infinite places included.
`point` and `measure` give the resulting tuple and the product quotient
measure on its centralizer quotient.

Absolute convergence is tracked explicitly. For any single lift,
`OrbitalLift.pull` is linear by evaluation on representatives of the
quotient. The integrable pullbacks form `OrbitalLift.convergent`, and
`OrbitalLift.integrate` is linear on this subspace by additivity and
homogeneity of the integral. `extendedIntegral` extends this linear form
algebraically to the test space. Its values away from the convergence
subspace have no integral interpretation.

`HeightOrbits.values` combines these linear forms and divides each by
$\prod_w b_w$. For a test given on the chosen component by a product,
`converges` proves absolute convergence from the local integrability
hypotheses. If the corresponding local integrals are $b_w z_w$,
`product_value` evaluates the normalized form as $\prod_w z_w$ by the
product integral formula. Thus the extension choices disappear for these
products. `values_eq_invariant` identifies the result on all tests with
an ordinary basis coordinate when its `OrbitalRatio` holds for the
product of the normalization factors. That hypothesis includes convergence
on the whole test space.
