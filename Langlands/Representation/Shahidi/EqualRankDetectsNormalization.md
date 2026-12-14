# Determining the Kirillov normalization from the diagonal pair

`SelfDualDiagonalComparison` concerns a generic supercuspidal representation paired with itself, with all matrix measures formed from the self-dual scalar measure.

Suppose this comparison holds in rank $n+2$. Write $c$ for a common positive scale normalizing the reflected Kirillov pairing and $\kappa$ for the principal orbit mass ratio. For any normalized Whittaker pairing, use its functional in both slots, and its Hermitian dual on the JPSS side. Choose a real spectral parameter far enough to the right for the coefficient and the geometric series, avoiding the finitely many denominator roots of the gamma factor.

At this parameter `equalRankStableCoefficient_mul_mass` identifies $\kappa/c$ times the local coefficient value with the signed gamma value. The assumed diagonal comparison identifies the same signed value with the coefficient itself. A source section from the coefficient definition witnesses a nonzero coefficient value, so cancellation gives $c=\kappa$. This proves the required pairing normalization for every such form.

Applying the calculation to the inverse character and transporting the normalized pairing by reflection gives `exactAdjacentNormalization_of_diagonalComparison`. Thus the diagonal comparison in the smaller rank suffices to remove the scaling from the next adjacent calculation.
