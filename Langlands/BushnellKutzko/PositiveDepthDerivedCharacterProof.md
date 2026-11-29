# Depth lowering for a derived stratum

Conjugation of a character on a normalized subgroup transports a nonzero
eigenvector by the inverse group element. For a trace-twisted simple
character, two coefficients in the original filtration step with equal tame
corestriction differ by an adjoint image. Choosing the mixed-lattice preimage
and applying `positiveDepthTwistConjugation` changes the contained twist to
one with the second coefficient.

The trace dual exchanges the step `t` with `1 − t`, reversing inclusions
between filtration steps for two chains. For a second chain normalized by
the same coefficient field, valuation scaling and the critical exponent
comparison give a simple stratum with the same coefficient whenever its
normalized index is at most that of the original simple stratum.

## Nonfundamental derived stratum

`nonfundamentalDerivedCharacter` uses a nilpotent element of the derived
coset to find a new chain with smaller normalized index. The containment
of the derived coset in the new filtration step gives the inclusion of the
complementary positive unit levels by trace duality. The corestriction lift
in the intersection of the two filtration steps gives a conjugate twist
whose trace character is trivial on the new character group. The lower-index
transfer supplies a simple character agreeing on the overlap, so character
propagation puts it in the representation.

## Nonsplit fundamental derived stratum

`nonsplitDerivedCharacter` transports the irreducible-power polynomial to
the local field of the coefficient and uses `nonsplitRefinement`. The refined
derived stratum has the same normalized level as the original one. Its lifted
chain admits a simple stratum with coefficient `β` at index `b`, and its unit
subgroup at index `b` lies in the original unit subgroup at index `m` by trace
duality. The proof lifts the original corestriction value into the intersection
of the two negative filtration steps and calls the lift `p`. Its derived coset
on the new chain agrees with the simple derived coset, so `refinement_aux`
gives a simple parameter `β'` congruent to `β + p` modulo the step `1 − b`.

Transfer at index `b−1`, followed by twisting by `p` and propagation, supplies
a contained character on the chain of the refinement. The congruence of
`β' − β` with `p` makes their trace characters equal on the group at index
`b`. The twist correspondence for the refinement therefore identifies the
contained character with a simple character for `β'`. Its normalized index is
`(b−1)/e(𝔄')`, strictly smaller than `b/e(𝔄') = m/e(𝔄)`.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129, 1993, (8.1.10)–(8.1.15),
printed pp. 271–274 (PDF pp. 283–286), `bushnell-kutzko-1993-admissible-dual-gln`.
