# Reduction of the GL chamber identity to adjacent swaps

This module implements the permutation induction in the $p$-adic GL case of the reduction of AGIKMS v3, §§2.1–2.3. The conclusion of `chamberCoefficient_of_adjacent` is `BlockModels.ChamberCoefficient`. There are two inputs.

* `JacquetExistence` provides a Jacquet family for any nonzero inducing Whittaker functional on a tensor of irreducible tempered blocks.
* `AdjacentFor` requires the integral coefficient law for swapping any two adjacent blocks, in every rank and with every choice of the other blocks. It includes exchanges inside a longer list.

`HasCoefficient` formulates the law for given inducing blocks and a permutation. For any nonzero inducing Whittaker functional it prescribes the target by `permutedDual`. It quantifies over both Jacquet families and all scalar tables with the specified pair factors on inversions. Keeping these tables independent of operator presentations makes it possible to use their restrictions at intermediate steps.

For the identity permutation, `permutedDual_one` identifies the inducing functionals, and `JacquetFamily.unique` identifies the continued functionals. The inversion product is empty and `intertwiningIntegral_one` identifies the integral operator with the identity.

For a length-additive product $\tau\sigma$, `HasCoefficient.mul` takes the intermediate inducing functional $\omega\circ T_\sigma^{-1}$, where $T_\sigma$ reorders the tensor factors. `permutedDual_ne_zero` and `permutedDual_mem` verify the existence hypotheses for a Jacquet family for this functional. `permutedDual_mul` shows that transporting the intermediate functional by $\tau$ gives precisely the prescribed final one. The disjoint inversion decomposition supplies the scalar data for both laws, including the dual polynomials, with the second table indexed by the original labels via $\sigma^{-1}$. Apply `IntegralComparison.mul` with the same intermediate family on both sides.

Finally `HasCoefficient.of_adjacent` inducts on the inversion count. A nonidentity permutation $w$ has an adjacent right descent $s$ and $w=(ws)s$ with additive lengths. Apply the induction hypothesis to $ws$ with the reordered blocks, and the adjacent hypothesis to $s$. For any given `Operators` presentation the tables and their certificates are its own, which yields the asserted chamber equation. The argument leaves the adjacent identity and existence of the Jacquet families as explicit hypotheses.
