# Identifying the maximal reduction with local packet operators

`CoTempered.LocalTowerStatement` transfers the maximal reduction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6.2, Lemma 6.2.1, to the operators on a local packet table. It also uses the residual calculation of §6.3. It is a derived and conditional formulation of the passage between the two descriptions of normalized induction.

## Identification of the equations

A `TowerModel` identifies the inducing occurrences, the occurrences marked by a constituent, and both component quotients, preserving the characters. It identifies the component of each word and takes the tower's inclusion of components to the map given by padding the residual representative. For each marked occurrence, `MatchesInduction` gives an equivalence of the induced representations over the identified point groups. This equivalence intertwines the two families of operators on the whole induction and carries the image of one inclusion onto the image of the other. Different occurrences can use different equivalences.

The first assertion gives restriction of the tower character whenever the local splitting satisfies the pairing condition. It also identifies the scalar equation for each tower word in the image of `word` with `OnSummand` on the corresponding local inclusion. Equality of the two images suffices because the operator acts on the codomain of the inclusion.

## Which stages need the scalar test

`MaximalTests R` is a predicate on a presentation, its occurrence correspondence and its splitting. The second assertion assumes that this predicate suffices to prove action of the full flip on each inclusion for a one-block presentation satisfying `Realizes`. `SingleStage` places these tests on a one-block stage with the generation and residual data and with the trivial permutation operator represented by the identity group element. The word for the full flip represents the unique reflection. Thus the test combines with the residual calculation and generation to give all the one-block equations.

`Tower.Covered` requires these stages along the successive cuts of the tower. The zero-block stage requires no test. `HasTower` includes this condition, the identification at the top and normalization for the merged general linear operators. Given such towers for the realized splittings of a compatible packet, together with ambient multiplicity-freeness, the conclusion is `R.Scalar x`. This quantifies over all local presentations and all intertwiners from each marked irreducible. The existence of these towers, normalization and the implication from the test predicate to the reflection equation remain hypotheses.
