# Restricting to the merged two-block group

The adjacent two-block group embeds into the ambient general linear group through one
factor of the merged Levi. Fix an ambient point \(g\) and a linear functional on the
tensor of the inducing values in the other factors. The section `adjacentPairSlice`
evaluates the outer induction at \(g\), evaluates the other inner sections at their
identities, and contracts those values against the functional. The equivalence
`adjacentMergedInducedEquiv` identifies the remaining section with the standard
two-block induction.

The theorem `adjacentPairSlice_eval` computes the value at a two-block argument \(h\).
In the ambient section, evaluate at the image of \(h\) times \(g\), regroup and
contract the coefficients by `adjacentPairSliceValue`, and multiply by the inverse
outer half-modulus at the image of \(h\) in the merged Levi. The proof uses
`adjacentTensorStages_inner_eval_map` to express the regrouped evaluation as the
tensor product of the inner evaluation maps. Contraction commutes with these maps
by multilinearity, which Lean checks on pure tensors. The embedding uses identity
arguments in all other slots, and `adjacentMergedInducedEquiv_eval` identifies the
remaining evaluation. This restriction is derived from induction in stages and
tensor contraction for the adjacent-operator comparison.

The theorem `adjacentPairSlice_translate` compares the slices at \(g\) and at
the image of \(h\) times \(g\). It follows from the evaluation formula and
multiplicativity of the embedding and the half-modulus.

The theorem `adjacentPairSliceValue_integral_at_one` compares the ambient
adjacent integral with the signed two-block integral on the slice at the
identity. Both outputs are transported to the coefficient order of the source.
In `adjacentIntegralStages_eval`, the merged slot uses the two-block operator
followed by evaluation. Contracting commutes with this map because the
evaluations at the other slots are unchanged. The theorem
`adjacentPairSliceValue_integral` obtains the comparison at every pair argument
from the identity comparison and equivariance under right translation. The theorem
`adjacentPairSliceValue_separates` follows from separation by linear
functionals on the outside tensor and the two tensor regrouping equivalences.

`AdjacentCompactOutsideDual` uses the outside carriers before twisting.
`adjacentOutsideDualAt` reads a fixed functional in the same carriers of the
twisted product. `adjacentPairSliceValue_congr` compares the two value maps
on pure tensors by regrouping and contracting the outside factors. In the
merged slot the inverse value transport on pure tensors uses only the
transport of the block shape.
