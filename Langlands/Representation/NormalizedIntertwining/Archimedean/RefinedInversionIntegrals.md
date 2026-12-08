# Inversion radicals for refinements of archimedean block permutations

A permutation of whole blocks induces the same permutation of matrix coordinates
after refining those blocks. `weylRepresentative_refinedPermutation` applies the
Tits lift to this equality. In particular its signs agree before and after
refinement.

`integrable_inversionRadical_refinedPermutation_iff` and
`integral_inversionRadical_refinedPermutation` identify integrability and Bochner
integrals of a common function on the ambient group. The proof uses
`TransferCombinatorics` to express each product measure in the individual
inversion roots of the common coordinate permutation. The same sigma-finite
measure on the field occurs in each coordinate on both sides.

These are the permutation and integration identities used when replacing blocks
by their inducing data in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.11, p. 641. They compare the integration
domains independently of the maps between induced representations.
