# Standard measures and Jordan data at one twist

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, the passage from (2) to (5) fixes a twist before applying
the local descent lemma to each ordinary class. `CoverMap.StandardChart`
keeps the original Lie orbit measure for one such class, with the image
of the common representative as its base point and the inclusion of the
smaller Levi as its group map. The largest compact subgroup of the
stabilizer has volume one.

`exists_chart` uses `CoverMap.lifts` and `ClassChart.exists_standard`.
It assumes regular torus data for the representatives upstairs and the
chosen ordinary vector, together with centrality of the image of the shift.
`coordinates` identifies the Levi downstairs by the identity, uses the
cover square on rational points upstairs and computes both maps into
the ambient centralizer using the defining composite of the face.

Given `DiagramGeometricExpStatement`, `jordan` supplies the Jordan
factorization of the matching element and the subgroup logarithm in
this chart. The two inclusions place the neutral Levi centralizer between
the smaller Levi and the ambient connected centralizer. They allow a
proper smaller Levi.
