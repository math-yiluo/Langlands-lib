# The residue image for a Speh block and a square-integrable block

`spehDiscretePairResidueImage` proves
`SpehDiscretePairResidueImageStatement`. Mœglin and Waldspurger use this
factorization in *Le spectre résiduel de GL(n)*, §I.6.2 (i), printed
page 620. Their Lemma I.6.1 identifies the replacement segment heads for
the residue of the square-integrable pair.

The proof uses the split embedding from §I.6.3. In centered parameters
the two pieces of the Speh block are the square-integrable block at
offset `−(a + 1)/2` and the shorter Speh block at offset `1/2`.
First move the external block across the shorter Speh block. The
induction hypothesis makes this swap holomorphic at the shifted
parameter. Then move the external block across the square-integrable
piece, using the scaled presentation for this pair.

The regular reverse operator annihilates the scaled value of the
square-integrable pair. Its kernel is equivalent to the product of the
twisted union and intersection heads, with the intersection term omitted
in the boundary case. Corestriction to that kernel gives the pair
factorization. Induction in stages carries it to the three-block
operator, with the shorter Speh block as the spectator.

The shift of the first parameter cancels in the scalar cutting out the
polar hyperplane. The scaled refinement square therefore identifies the
coarse scaled value after the injective target embedding with the fine
scaled value composed with the source map. The equivalence between the
grouped product and the displayed residue inducing data gives the
required factorization of the given value `Q.value s`.
