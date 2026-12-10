# Weighted fixed-point sums on the conjugate trait

`cmHarrisReducedNormalLefschetzCoefficient` is the scaled transporter followed
by the weighted reverse map on the normal refinement, reduced at the
coefficient uniformizer before transport to the single-place associated
system.

`cmHarrisNormalLefschetzModelFixedPointSum_eq` compares its place-model
fixed-point sum with that of the refined point-count coefficient on the
conjugate trait. The normal model sum is multiplied by the residue-prime power
of the point-count coefficient. The refined point-count sum is multiplied by
the product of the lattice scaling and the transporter scaling. The theorem
assumes finiteness of the geometric fixed-point set for the indicated
Frobenius power.

The proof assembles the stagewise equality from
`cmHarrisNormalLefschetzLambdaModelCoefficient_eq` into an equality of weighted
coefficient diagrams. Linearity passes the weights to the fixed-point sums.
The sums before and after each identification with the common single-place
diagram agree by `placeModelFixedPointSum_transportCorrespondenceCoefficient`.
