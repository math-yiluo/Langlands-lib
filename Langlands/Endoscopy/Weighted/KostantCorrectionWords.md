# Reduced words and inversion sets

For the Weyl correction formula, `reduced_exists` supplies a minimal word for each
Weyl element. `reduced_snoc` recovers a reduced prefix and positivity of the
transported last simple root. `roots_one` and `roots_step` compute the corresponding
inversion sets.

The words here are the lists from `KostantCorrectionStatement`, evaluated as
products in the Weyl subgroup of the automorphism group of the root datum.
To use the word lemmas on the character lattice, the proof identifies their
images under `RootPairing.Equiv.weightHom` by list induction. This homomorphism
is injective. By induction on the Weyl subgroup, each image belongs to the
reflection group. `exists_word_eq` now supplies a word, and `Nat.find` takes
the least possible length.

Write $w$ for the product of a prefix $L$ and $a$ for the last simple root.
A shorter expression for $w$ would shorten the word for $ws_a$ by appending
$a$. If $wa$ were negative, `exists_word_delete` would express $ws_a$ by
deleting a letter from $L$, again contradicting minimality.

For the root recursion, positivity and negativity are tested by the sign of
height. Since height never vanishes on a root, `correctionRoots p w` equals
`inversionRoots` from `PositiveRootWord`, the positive roots whose preimages
under $w$ are negative. This set is empty at the identity. For $wa$ positive,
`inversionRoots_mul_simple` inserts $wa$ on passing to $ws_a$, and its
preimage $a$ proves it was absent before. This last fact permits a product
over the enlarged set to be split without counting a factor twice.
