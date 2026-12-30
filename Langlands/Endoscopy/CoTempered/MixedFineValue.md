# The normalized value on the split middle induction

`exists_bijective_middleFineValue` gives the fine operator needed in
`MixedMiddleHolomorphyStatement`, conditional on `CoTemperedHalfShiftStatement`.
It concerns the refined blocks after the pinned pullback, before changing
the normalizing factors. Write \(R\) for the base row and \(P\) for the
complementary row. The ordered blocks are \((R,R,P)\) with shifts
\((-1/2,1/2,0)\). The two rows may be attached to arbitrary swapped
tempered families as in `CoTemperedHalfShift`. Each is irreducible by
the row data. `ArthurRow.isAdmissible` obtains admissibility by
transporting it along the equivalence in `HasParameter`.

The proof uses the inversion criterion `normalizedHolomorphic_of_rankOneInversions`.
For an inversion \((i,j)\) of a permutation \(\sigma\), require holomorphy
of the two-block exchange in both orders with the parameters attached to
their blocks. This gives holomorphy for \(\sigma\) and also for
\(\sigma^{-1}\) on the permuted data, since each inversion \((a,b)\)
of the inverse comes from \((\sigma^{-1}b,\sigma^{-1}a)\).
After both permutations the block data agree with the original data.
`holomorphic_iff_of_block_data_eq` transports the forward holomorphy
to this presentation. Thus `normalizedValue_bijective_of_inverse_holomorphic`
applies with `normalizedCocycle`, and the forward value is bijective.

For the refined transposition, `mem_refinedPermutationInversions_iff`
reduces all inversions to the unique coarse inversion \((0,1)\).
The inner positions of its first member give the two copies of \(R\),
and the second member has the single inner block \(P\). At coarse
parameter zero their exchanges in both orders are exactly the two
conjuncts of `CoTemperedHalfShiftStatement` for each sign. No exchange
between the two copies of \(R\) is required.
