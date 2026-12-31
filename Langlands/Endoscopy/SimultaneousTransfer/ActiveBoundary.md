# Limits of norms of active regular classes

Fix local matching data $A$ over a nonarchimedean local field. For a
source orbital class $x$, `A.activeLocus x` is the set of rational points
of the base target group related to at least one regular rational source
point whose evaluation on $x$ is nonzero. Different terms of the same
matching sum can cancel, so this definition keeps track of individual
source evaluations. Geometric conjugation preserves membership by changing
the target conjugator in the norm relation. The set lies in the matched
locus.

Assume characteristic zero for the remaining assertions. Every strong
base target point is regular. Its full fixed subgroup is a torus by the
norm data, so the regularity criterion for geometrically inner twists in
`NormAuxiliaryRegular` applies directly downstairs. Thus any compact set
of strong points has closed rational twisted conjugacy saturation by
`RegularSlice.isClosed_saturation`. The saturation consists of strong
points by conjugation invariance.

For a compact regular source set $S$, `NormData.compact_regular` gives
compact strong representatives of its norms up to rational conjugation.
The closed saturation hence contains even the closure of the norm region,
proving `closure_normRegion`. If $x$ belongs to `A.boundedClasses`, lift
each point of the active locus through the auxiliary projection. It gives
a strong row, so its projection belongs to the norm region for the fixed
compact regular set bounding $x$. Consequently `closure_active_of_bounded`
puts the whole closure of the active locus inside the strong locus.

`irregular_of_singular` also shows that both coordinates of a limiting
pair in `A.singularPairs` exhibit degeneration. The target is outside the
strong locus by definition. If the source were regular, `NormData.compact_near`
would give a single compact strong set of representatives for matches
near this source. The complement of its closed saturation on the target
and the given source neighborhood would separate the limiting pair from
all regular matching pairs.

These are derived support lemmas for the matching problem of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i), pp. 95–96. They do not assert existence of transfers.
