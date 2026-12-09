# Stable class measures on the unitary product

A stable class measure package lists one representative from each conjugacy class in a stable class, with compatible orbit measures of a common trace-density scale. This module constructs such packages for the unitary product at the Harris signature and gives a version with representatives on the diagonal torus.

## Finite covers of stable classes

`exists_conjClass_representatives` takes a finite family in a group and chooses one element above each conjugacy class in the image. `nonempty_stableClassMeasures_of_cover` applies this construction to a finite family that meets every conjugacy class in a stable class and carries orbit measures of the required density. `nonempty_torusStableClassMeasures_of_cover` performs the same construction for a family of torus points, and `TorusStableClassMeasures.toStableClassMeasures` forgets the torus coordinates.

For the Harris signature, `isStablyConjugate_unitary_iff` identifies unitary stable conjugacy with Harris stable conjugacy of the inverse chart images. The finite family in `exists_unitaryStableClass_cover` comes from the normalized representatives of the Harris stable class. Let \(G_1\) be the norm-one slice and \(U\) its multiplier-one subgroup. If \(G_1\) has a second coset modulo \(U\), the construction also includes the conjugates of the normalized representatives by a fixed element of that coset. A \(G_1\)-conjugator in the second coset differs from the fixed element by a factor in \(U\), so the family meets every unitary conjugacy class over the Harris class.

## Existence of the measure packages

`nonempty_unitaryOrbitMeasures` starts with Harris orbit measures at a point with semisimple inverse chart image. Restriction to \(U\) and transport along `harrisNormOneGroupChart` give unitary orbit measures at any positive trace-density scale, for the transported ambient Haar measure. Semisimplicity is stable under placewise matrix conjugacy, so every member of the finite cover has these measures. This proves `nonempty_unitaryStableClassMeasures` at the image of the normalization of a semisimple Harris point of positive multiplier.

For the torus version, `isEllipticPoint_torusPoint` reads the characteristic roots of a torus point from its diagonal entries, which lie on the unit circle. Conversely, `exists_isConj_torusPoint_of_semisimple` uses a signature-orthonormal eigenbasis at each place to conjugate a semisimple elliptic point with \(n\le p_\tau+1\) to a diagonal matrix. Each eigenvalue can be written as \(e^{i\theta}\). If the normalization of a semisimple elliptic Harris point maps to a torus point, every member of its unitary stable class is semisimple and elliptic. Replacing the finite cover by its diagonal representatives and choosing their orbit measures proves `nonempty_unitaryTorusStableClassMeasures`.
