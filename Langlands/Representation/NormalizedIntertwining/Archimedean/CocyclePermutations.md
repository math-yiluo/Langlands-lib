# Reduction of composition to length additivity and adjacent inverses

`linearMap_comp_of_length_additive_of_adjacent_inverse` concerns linear maps between spaces indexed by permutations. The length of an arrow from \(u\) to \(v\) is the inversion count of \(vu^{-1}\). If the arrows compose whenever lengths add and opposite arrows for adjacent transpositions are inverses, then every pair of consecutive arrows composes.

The proof uses induction on the length of the second arrow. A right descent of its relative permutation factors the arrow through a shorter one following an adjacent transposition. The adjacent step either extends the length of the first arrow by one or shortens it by one. In the first case, length additivity composes these arrows. In the second case, length additivity factors the first arrow through the intermediate permutation, and the two adjacent steps cancel.
