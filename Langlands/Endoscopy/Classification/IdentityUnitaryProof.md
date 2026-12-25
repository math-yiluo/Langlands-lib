# Counting nonunitary terms on identity-component tests

`identityUnitary` proves [the criterion for detecting unitarity](IdentityUnitary.md). The proof uses full-group character independence through `ECR.OccurrenceTest.counter` from `Langlands.Endoscopy.ECR.OrdinaryMultiplicity`.

## A functional on restricted characters

For the specified open subgroup $U$ of $H$, take $\chi$ equal to one on $U$ and minus one on its complement. When the index is two, membership of $xy$ in $U$ says precisely that $x$ and $y$ have the same membership status. This proves multiplicativity. At index one the character is trivial. The subgroup is clopen, so $\chi$ is locally constant. Its kernel is open and its values have norm one.

On full-group distributions take the linear functional which on an admissible irreducible character returns one if its representation is nonunitarizable and zero otherwise. The defining predicate is preserved under equivalence by `isUnitarizable_iff_of_equiv`. To act on arbitrary functions of identity tests, first substitute $f+\chi f$ for the test. This vanishes off $U$. Next use a linear left inverse of the inclusion of distributions into all functions of full tests, then apply the functional. The choice of left inverse has no effect on the characters considered here.

Indeed `Character.distribution_twist_weightedTest` identifies the result of the substitution on a restricted character with the sum of its full character and the full character of its twist. The twist is still smooth, admissible and irreducible. By `isUnitarizable_twist_iff` its unitarizability is equivalent to that of the original representation. The resulting functional thus counts each nonunitarizable term twice.

## The sum and the packet

`LocalGroup.unitary_of_sum_mem` proves that `UnitarySpan` is contained in the kernel by checking its generators. For a sum in the statement, twice the cardinality of the set of nonunitarizable indices must then vanish in $\mathbb C$. Hence the set is empty. There is no division by the size of a label fibre or a determinant orbit.

`PacketTable.index_smul_arthurTrace` uses `Spectrum.distribution_shift` with representative zero, so every pairing evaluates to one. The component index is nonzero, and at positive degree `PacketTable.components` identifies the actual index with the prescribed one or two. Apply the preceding criterion to the sum over the original occurrences. Conversely, given `UnitaryMembers`, each summand is a generator of the span. Sum them and multiply by the inverse index.
