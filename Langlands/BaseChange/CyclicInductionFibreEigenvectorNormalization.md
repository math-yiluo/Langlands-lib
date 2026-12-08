# Eigenvector normalization of the cyclic induction fibre identity

The two transfer scalars are nonzero sign eigenvectors for the same cyclic generator, with sign \((-1)^{(r+1)(d-1)}\). Their ratio is fixed by the generator and comes from a unit of the base field. Scaling the eigenvector by that unit scales the transfer factor by its character value.

`cyclicInductionFibreEigenvectorNormalization` uses the inverse character value to scale an upper matching test and applies the fibre comparison for the original eigenvector. The upper character distribution is linear in its test. Multiplying both convergent sums by the character value gives the fibre comparison with the new eigenvector, using the same upper coefficients and the correspondingly scaled lower coefficients. This applies the factor normalization of Henniart–Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*, §§3.4–3.6, in the comparison of §8.10.
