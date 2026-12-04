# Diagonal representatives for covered determinant-power cosets

Setting: \(\sigma\) is a central two-cocycle on \(\mathrm{GL}_r(F)\) over a field \(F\) with values in a commutative group, and \(e\) a natural number. The statements about standard Levis \(I \subseteq J\) of the Kazhdan–Patterson type covers take a nonarchimedean local field with \(n\)-th root-of-unity coefficients, \(n \ne 0\) in the field, and local splitting data.

For an element of a covered standard Levi, take a diagonal matrix in each block with the same determinant as that block. Combining the block diagonals gives an ambient diagonal. A lift of this diagonal lies in the preimage of every standard Levi, and dividing the original element by the lift leaves determinant one in each block.

`exists_mul_coveredLeviPowerSubgroup` gives the resulting factorization in the actual covered Levi, with the second factor in its determinant-power subgroup. In a refinement the first factor can be taken in the finer Levi, where it also normalizes the relative split radical.
