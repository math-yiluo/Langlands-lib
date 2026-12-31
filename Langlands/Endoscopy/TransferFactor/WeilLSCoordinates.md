# Coordinates on the connected centralizer

`Weil.LS.family` associates to each element $c$ of the identity component
of $Z(\xi)$ from Langlands–Shelstad (1987), §1.2(iii), its preimage $t_c$
in the dual torus of a choice from §§1.3 and 3.1. The common dual torus
for the two splittings lies in the endoscopic extension, so $c$ centralizes
it. The ambient splitting identifies its centralizer with the torus.

The conjugation implementing the Weil action in the endoscopic
$\chi$-embedding of §2.6 uses a Tits representative and the endoscopic
section, both in the extension. Hence $t_c$ is fixed under the Weil action.
Density and the finite splitting field give Galois invariance, as in
[local conjugacy](WeilLocalConjugacyProof.md).

Continuity follows from the weight argument of
[the pinned matrix torus](../Cover/PinnedMatrixTorusProof.md). After a
fixed basis change the diagonal entries are the evaluations at the weights
transported to the cocharacter lattice. These weights generate the lattice,
since a character of the quotient would be invisible to a faithful matrix
representation. Thus every coordinate varies continuously.

`Weil.LS.pinned` compares coordinates in different admissible pinnings.
Commutation with each root subgroup implies triviality on every endoscopic
coroot. Two conjugating identifications differ by a Weyl action, whose
displacement lies in the coroot span, as in
[the comparison of conjugating isomorphisms](SplittingChangeReduction.md).
