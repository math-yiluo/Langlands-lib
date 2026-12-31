# Cuspidal data of the continued images

`HasSlotExpansion` expresses a square-integrable expansion directly
in block parameters for a permutation preserving block sizes. Its
coefficients are meromorphic in the full character coordinates, with a
common holomorphy domain containing the imaginary subspace. On sufficiently
regular parameters the expansion gives `datumPermutationOperator`, and
at the specified imaginary parameter it gives the indicated output.
`DatumGramContour.isSlotImage_iff` identifies this condition with the
Weyl image in any contour with a coroot chart. The proof uses
`datumPermutationOperator_eq` on the invariant input, and
`datumBlockEquiv` to pass between the two parameter spaces.

`HasSlotExpansion.mem_of_regular` propagates a submodule condition.
Suppose that sufficiently regular outputs which belong to the
square-integrable inducing space lie in a given algebraic submodule.
On the intersection of the two regular chambers the expansion already
gives square-integrability. Apply any algebraic linear functional
annihilating the submodule to the finite sum. The result is meromorphic
and vanishes on that chamber. `eqOn_of_regularParameter` gives vanishing
at the imaginary point. The double annihilator criterion proves
membership without any closedness assumption.

For `HasSlotExpansion.permutedSection` the submodule is the coefficient
space for the permuted tuple. Domination in the convergence chamber
and `datumPermutationOperator_mem_datumCoefficientSpace` give the
hypothesis above. The continued image is therefore a section with that
permuted cuspidal datum.

Finally `HasSlotExpansion.adjacent` preserves the same input and output
when changing the imaginary parameter while retaining the difference of
the adjacent coordinates. The coefficients are translated by the old
parameter minus the new one. Imaginary translation preserves regularity,
and `datumPermutationOperator_adjacent_congr` identifies the two
integrals on the chamber.
