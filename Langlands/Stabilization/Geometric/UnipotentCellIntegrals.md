# Conjugacy classes with an open radical intersection

In the unipotent induction calculation of J. Arthur, *A stable trace
formula I. General expansions*, §2, pp. 30–34, one needs to control the
classes occurring after integration over a radical. The following are
measure-theoretic consequences of the rational support criterion and the
orbital normalization of §1, pp. 18–19, (1.4).

Fix an induction `I`, a unipotent series `Q` on its Levi and a source label
`y`. `LeviInduction.Target` is the height subgroup on the corresponding
target component. `cells` consists of the points whose conjugacy class
in this subgroup meets the translated radical on a set of parameters
with nonempty interior for some rational parabolic with that Levi.
The translate uses the unipotent factor of the source representative.
`cells_conj` follows by equality of the two classes.

`cells_iff` uses `UnipotentBoundedStatement` and the first assertion of
`UnipotentRadicalSupportStatement`. A point in the set has a rational
unipotent representative in its class. The component indices cover this
representative. Central height correction brings a conjugator into the
height subgroup, so the corresponding pure orbit point is conjugate to
the given point there. The converse uses conjugacy invariance.

A target series with finite label type gives finiteness of the component
indices. `measurable_cells` takes the union of the classes of just those
pure representatives belonging to the set. `ConjugacyMeasureStatement`
applied to the zero measure gives Borel measurability of each class.
The topology used here is the subspace topology of the closed height
subgroup in a finite product of locally compact second countable groups.

For any invariant sigma-finite measure carried by this set,
`integrable_cells` applies `OrbitalMeasureExpansionStatement` to all the
pure representatives. They are distinct up to conjugacy since conjugacy
in the subgroup implies conjugacy in the product. The component quotient
measures transported from the target series give absolute convergence
on each orbit. The expansion then gives integrability of the restriction
of every geometric test. Neither result asserts that an induced measure
is carried by this set. That requires an almost-everywhere assertion on
the radical.
