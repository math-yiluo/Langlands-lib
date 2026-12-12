# Multiplicities in finite character sums

`finiteCharacterSum` adds the ordinary distribution characters of a finite family on the same global test function and with the same Haar measure. If each member of two such families is unitary, irreducible, and has a global character, `exists_equiv_of_finiteCharacterSum_eq` turns equality on all global tests into a bijection of the two index sets that matches bounded equivalence classes.

The proof uses trace cyclicity to show that a bounded intertwining equivalence preserves the ordinary character. It then groups the disjoint union of the two index sets by bounded equivalence and applies `globalCharacter_linearIndependent_of_pairwise_inequivalent` to the difference of the character sums. The coefficient of each class is the difference of its two fiber cardinalities. Their equality gives a bijection in each class, and the fiber bijections assemble to the required equivalence.
