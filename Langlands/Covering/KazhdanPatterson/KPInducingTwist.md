# Norms of twists on block scalars

`InducingScalar.exists_twist_factor` gives a common positive number $t$ for the scalar tests used in the proof of Zou, Proposition 3.16. A character of the cover has norm $t^r$ on `scalarPowerLift` at $u$ in rank $r$, and norm $t^{d}$ on any lift of a diagonal matrix equal to $u^n$ on a block of size $d$ and the identity elsewhere.

The norm descends through the projection since its kernel has exponent dividing $n$. The descended character on the diagonal torus takes the same value on all one-coordinate insertions of a given unit, by `permutation_inv_mul_diagonalUnits_mul` for a transposition. Multiplying the insertions shows that the norm there factors through the determinant. Taking $t$ to be the value for a single insertion of $u^n$ gives both formulas by `determinant_leviEmbedding_eq_prod` and the determinant of a scalar matrix. `block_projection` identifies the inserted block matrix with its block-scalar description.
