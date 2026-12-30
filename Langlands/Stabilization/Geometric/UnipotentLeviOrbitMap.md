# Matching points in Levi charts

The transfer sum in Arthur, *A stable trace formula I*, §4, p. 64, is
indexed by rational conjugacy classes. The Levi comparison in §10,
pp. 139–140, motivates the following construction of the map between
regular rows. The geometric inputs are the Library's rational orbit
descent in `LeviClassDescent` and the conjugation identity in
`ParabolicOrbit`.

`pointFiber` forgets the regularity proof at a matching point on one
component. `LeviChart` uses the untwisted Levi coordinates on the two
components. Given an embedding of the component indices, charts on
those components and `LeviCoordinates.Corresponds` on the two point
fibres, `LeviChart.lift` recovers a regular ambient point. `lift_val`
identifies its value with the chart inclusion.

`lift_conjugate` first separates distinct components by injectivity of
the component embedding. On one component it identifies ordinary rational
conjugacy with the conjugacy for the identity twist. Reflection follows
from the correspondence, and preservation follows by moving the
conjugator through the chart. `orbitMap` uses coverage of the ambient
components with matches and then coverage of their point fibres.

At a finite place `corresponds_of_fibers` derives the required
correspondence from `leviClassDescent` when the matching loci are the
rational fibres of an invariant geometric regular class and its image,
which must also be regular. This allows empty rational fibres. The
identifications of these loci and the geometric regularity and invariance
are hypotheses. At the infinite places the componentwise correspondence
remains an input.
