# Central translation of archimedean semisimple support

The map $f(x)\mapsto f(zx)$ for a central point $z$ acts continuously
on source tests by `continuous_pull`. On the auxiliary space,
`continuous_pullAux` proves the corresponding result for $w$ upstairs.
Both proofs use `ArchRightTranslation`, since the central multiplication
can be written on the right. On the space of support bounds for the
auxiliary tests the translating element is the projection of $w$.

`source_mem`, `auxiliary_mem` and `stable_mem` describe the transpose
of any quotient map equipped with the corresponding `TestPullback`.
The specified semisimple set moves by **left multiplication** by the
translating element on the source or by its projection on the target.
For the source and auxiliary spaces we also transport finite sets of
rational orbits using equivariance of twisted conjugation.

For `project_move_over`, lift rational points along the surjective
auxiliary projection. Commutation with the central element upstairs
implies commutation with its projection downstairs. The identity of
twisted adjoint automorphisms descends along the same projection.
The support lemma `move_over` from `CentralSupport` now applies to the
commuting semisimple and unipotent decompositions downstairs.

Before stable summation, `individualMap` descends pullback using
`individual_pull` for measures satisfying `Aligned`. `individualPullback`
equips this map with its continuous action on tests, and `auxiliaryPush`
restricts the transpose to distributions with the prescribed support.

This is a consequence of the test and distribution topologies of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, pp. 120–122, and the central orbital identities of
`ArchCentralTranslation`.
