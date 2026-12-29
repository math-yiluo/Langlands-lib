# Moving orbital pairs from a fixed fiber

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1, pp. 119–120 and II.1.2, II.1.5, II.1.7,
pp. 185–187, 194–196, 199–203, use orbital distributions, central shifts
and Levi induction. The construction here isolates a finiteness argument
for the equisingular parabolic formulas in that setting.

## Transport of a measured point

`OrbitalSpace.PointShift` realizes a translation on the orbital quotient by
an equivariant homeomorphism of the point space. `PointShift.central`
constructs it for a central element of a twisted space when the action
is by conjugation and the raw Schwartz–Bruhat realization intertwines
translation with pullback. Centrality gives commutation with conjugation.

`push` retains the group, subgroup, quotient measure, character and scalar
of the given orbital integral. Equivariance makes the same subgroup fix
the shifted point. The integrand is the original integrand with the test
pulled back. This proves integrability, vanishing on the test kernel and
representation of the translated functional.

For `PointShift.hasValues`, take the preimage of a relevant point of the
target fiber. It is relevant by equivariance, and the fiber hypothesis
puts it in the given original fiber. Choose the fixed representative of
its rational orbit. After pushing the representative forward, change it by
conjugation using `OrbitMeasure.atTranslate`. Its character correction
keeps the distribution unchanged. Uniqueness on the test quotient now
gives membership for every distribution represented by this measure.

## One neighborhood for the moving fiber

`fiberOrbits` indexes exactly the relevant rational orbits with chosen
representative in the original fiber. The map forgetting relevance injects
this set into the finite orbit image in `OrbitalSpace.finite`.
`eventually_hasValues` intersects the separate neighborhoods for these
indices with the neighborhood where the fiber hypothesis holds.

`InductionRows.MovingRows` takes point formulas and face formulas along
each of those individual orbits. A common family of target distributions
on that orbit appears in the two formulas. The neighborhoods can depend
on both the orbit and the Levi indices. `MovingRows.pairs` identifies the
two induced values by `EquisingularPoint.induce_eq`, then applies the
finite intersection argument to the set of pairs in `orbitRows`. It also
intersects over the finite Levi indices. `MovingRows.interval` restricts
the conclusion to nonzero determinants, as required by the pair clause of
`Stages.IntervalTests`. The geometry giving the point and face formulas
and the preimage condition on semisimple classes remains an input.
