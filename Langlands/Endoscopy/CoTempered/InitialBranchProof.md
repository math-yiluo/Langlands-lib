# Assembling the initial Jacquet row

`initialBranch` proves `InitialBranchStatement`. The proof applies the five statements assumed by the implication, `InitialMVWStatement`, `InitialMovesStatement`, `InitialBoundedStatement`, `InitialPackingStatement` and `JacquetProjectionStatement`, to the inputs of the row. It then fills the fields of `InitialBranchComparison` from their conclusions and from the hypotheses of the row.

`InitialMVWStatement`, applied to compatibility with double duality and to `InitialMVW.Inputs`, gives the comparison of standard modules and the head rule at every irreducible class. `InitialMovesStatement` is applied to the actual negative operators of the negative models, the two presentations in `InitialMoves.Inputs` and the Jacquet runs. It gives the moves and the equality of positive and negative Jacquet multiplicities through the inverse permutation, at lengths at least two.

`InitialBoundedStatement` is applied to the separation hypothesis. Its segment part takes the bounded segment comparisons and gives `T.Previous` together with the even variant at every occurrence, used at the inducing occurrence. Its unitary part gives `InitialSupported` at every class carrying an `InitialBranch.Line`.

The proof then checks the hypotheses of `InitialPacking.Inputs`. At an absent block of a reduced occurrence, apply `first_zero_of_transfer` to the transferred stable sum and evaluate at the given occurrence. At a length-one class of an occurrence, the line hypothesis and the unitary part give `InitialSupported`, and its pair component restricts to the required pair restriction. The models are a hypothesis. `InitialPackingStatement` then gives the dual models. Its other inputs are `JacquetProjectionStatement`, the comparison of standard modules, the support and fixed-label hypotheses and the multiplicity comparison.

For the exponent-zero field, a class in `initialOnes` has its length-one block in the inducing parameter, and `D.param` identifies this parameter with the parameter of the inducing occurrence. The extra distinguished class has its own line hypothesis. In both cases the unitary part gives the rule `InitialZero` and the pair restriction. An Aubert commutation `AubertDerivative A F G` evaluated at basis vectors gives
$$
G(\mathrm{single}\ x\ 1)(y) = F(\mathrm{single}\ (A^{-1}x)\ 1)(A^{-1}y).
$$
Applied to the two assumed commutations, it gives the coefficient identities at exponent zero and for isolated induction. Together with the assumed isolated rank-one rule, these complete the zero and isolated fields.
