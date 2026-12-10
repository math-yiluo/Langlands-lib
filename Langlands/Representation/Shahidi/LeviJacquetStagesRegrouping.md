# Regrouping the flat adjacent integral sections

The three inducing factors carry individual determinant twists. The two
adjacent integral formulas in `LeviJacquetStagesFlatIntegral` flatten the target
sections through the corresponding zero-outer-twist models in stages. The
canonical flattenings in `JacquetThreeBlockRegrouping` instead start with the
nested normalized inductions of the twisted factors.

`leftNestedToFlatCanonical` and `rightNestedToFlatCanonical` express those
canonical equivalences with the nested sources written using `twoBlockInduced`.
`firstPairStagesFlatten_eq_leftNestedToFlat` and
`lastPairStagesFlatten_eq_rightNestedToFlat` identify the flat section obtained
from either stage model with the corresponding canonical flattening, for every
section of the ordered nested product.

The proofs compare the two descriptions on a section in stages. The
zero-twist pair equivalence applies the zero-twist identification and then the
equivalences of the two outer factors. Applying an equivalence composed this
way gives the two successive applications in `firstPairStagesToNested` and
`lastPairStagesToNested`. The coarse-stage comparison then identifies the two
values after flattening. Applying the same comparison to the inverse image of
an ordered section gives the equality on the whole nested product.

These are induction-in-stages compatibilities for composing the adjacent
operators in the multiplication of local coefficients, as in Shahidi,
“On Certain L-Functions,” §3.2 and “Fourier transforms of intertwining operators
and Plancherel measures for \(GL(n)\),” pp. 103–104. They follow from the
equivalence composition rule and the two coarse-stage section comparisons.
