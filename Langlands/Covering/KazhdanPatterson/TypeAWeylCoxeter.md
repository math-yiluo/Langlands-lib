# The type A Coxeter system and reduced Weyl lifts

`typeAWeylCoxeterSystem r` is the Coxeter system of type \(A_r\) on the
permutations of `Fin (r + 1)`. Its simple reflections are the adjacent swaps
`simpleSwap`, and its length is the number of inversions.

Appending a simple reflection to a minimal word bounds the length increase
by one. Applying the same bound a second time bounds the decrease by one.
The order of the two values in the swapped positions determines the strict
direction by `permutationInversionCount_lt_mul_swap`.

For right exchange, the proof inducts on a word whose product has a descent
at the two positions to be swapped. If the suffix has the descent, induction
deletes a letter in the suffix. Otherwise the first simple reflection must
reverse the order of the two values. An adjacent swap can reverse the order
of an increasing pair only if that pair is the swap's two endpoints.
Conjugating the right swap by the suffix permutation then gives the first
simple reflection, so right multiplication deletes the first letter.

The order of a product of two simple reflections is one for the same
reflection, two for disjoint supports and three for supports sharing a
position. The disjoint swaps commute. For neighboring swaps, conjugation
by either swap turns the other into the transposition of the two outer
positions. These calculations give the type \(A_r\) matrix and identify
its braid relations with commutation and the length-three relation.

`MonomialLiftData.simpleWeylLiftWord_eq_weylLift` applies the exchange
argument to the lifted simple representatives, assuming their braid
relations. Concatenating words when lengths add gives
`MonomialLiftData.weylLift_mul_of_length_add`. The singleton case gives the
chosen simple lift. These formulas give the Weyl-lift part of the
Banks–Levy–Sepanski monomial section.

Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Lemma 6.2(d), printed p. 34 (PDF p. 35), gives independence
under braid relations. Banks, Levy and Sepanski, *Block-compatible
metaplectic cocycles*, §2, Lemma 2(a)–(b), printed p. 141 (PDF p. 11),
use this independence and length additivity for the Weyl lifts.
[Matsumoto](https://doi.org/10.24033/asens.1174),
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131)
