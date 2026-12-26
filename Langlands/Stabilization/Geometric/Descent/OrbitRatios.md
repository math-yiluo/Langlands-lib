# Common ratios on local component-group orbits

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13, uses orbits of unipotent basis labels in the ordinary descent
formula (1.4). For the rational unipotent indices on one component,
this module makes a compatible choice of the ratios of orbital integrals
to basis distributions from *A stable trace formula I. General expansions*,
§1, pp. 18–19, (1.4).

Start with measured pure representatives and a normalization of their
rows. Assume conjugation compatibility of the tests and basis and local
transportability of these normalized lifts. If the label at $c$ lies in
the component-group orbit of the label at $b$, `realize_on_orbit`
transports the measure at $b$ by a lift of the conjugating component.
The comparison of orbital integrals with the independent basis identifies
the resulting label with the one at $c$ and preserves the ratio. Detection
of conjugacy at $c$ gives ordinary local conjugacy to its representative.
`OrbitalRatio.of_class_eq` moves the measure to that point.

`exists_constantOnOrbits` picks a single source index for each distinct
orbit meeting the rational indices. Moving its measure to every index of
the orbit gives `ConstantOnOrbits`. The property holds for every
normalization of the new rows because each normalized label is the
orbital label of the fixed pure representative. The construction needs
no choice of an index in an orbit disjoint from the rational indices.
It gives equality of ratios and leaves the uniqueness of measures at
a fixed ratio as a separate question.
