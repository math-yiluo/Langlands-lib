# Vanishing of pairings for unequal blocks

Let the section be automorphic on the two-block parabolic, cuspidal along
it and split equivariant. For unequal ranks `exists_blockSwapPacketL2_unequal`
expresses the squared norm of the incomplete Eisenstein series as a fixed
scalar times one integral on the imaginary axis. Its integrable density
`blockSwapSourceDensity` uses source frequency $y=2\pi x_0$, target frequency
$a^{-1}yd$ and kernel $|a^{-1}|$, where $a$ is the chart scale and $d$ the
transported coroot value.

The proof uses `exists_blockSwapPacketL2` and `exists_blockSwapSourceGram`
on a common contour to the right of one. `blockSwapSourceMatching_eq_one`
reduces the finite sum to the identity class. `blockSwapSourceGramTerm_one`
separates the compact variable, so both integrals factor by the scalar
multiplication rule. The height weight shifts by `hasBlockSwapGramShift_const`
with constant one and zero residue. The conjugated coefficient formula for
`blockSwapContourWeight` and `heightProfileEval_rescale` give the stated
density including its Jacobian.

For a vector pairing to zero with every `twoBlockProfileDifference`,
Cauchy–Schwarz gives the bound of `twoBlockProfile_detection` with a
singleton index set and zero residue coefficient. A nonzero pairing would
force that coefficient to be nonzero. This proves
`blockSwapProfilePairing_eq_zero_of_ne` for unequal ranks without assuming
anything about continuation of a swap operator.

For a cuspidal pair section, `equal_ranks_and_speh_of_blockSwapProfilePairing`
combines this vanishing with `speh_of_blockSwapProfilePairing`. A nonzero
pairing annihilating the given differences forces equal ranks. Under unitary
central characters and the line pole and right continuation hypotheses for
equal ranks, it gives the length-two Speh classes, equality with the proposed
local eigenvalues at parameter one and proportionality to evaluation at one.
The Hecke annihilation hypothesis remains explicit throughout.
