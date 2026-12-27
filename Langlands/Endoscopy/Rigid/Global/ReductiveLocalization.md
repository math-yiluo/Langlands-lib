# Localization of global reductive cocharacters

`reductiveLatticeLocalization` is the component at \(v\) of the lower
localization arrow in Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, §3.8, Theorem 3.8.1. It takes
compatible presentations of \(G\) and \(\bar G=G/Z\) as parameters.
`compatibleChoices_nonempty` supplies such data for any reductive pair.

The map first takes the orbit sum on absolute divisors. To change the
local quotient into completed coordinates, `fundamentalCompletion_augmentation`
compares the generators of the two augmentation groups. The stabilizer
of the chosen position is the image of the local Galois group. The
commuting square on fundamental groups transports the image of
\(\pi_1(G)\), and equivariance transports each difference of translates.
Surjectivity of the comparison on \(\pi_1(G)\) gives the reverse
inclusion. `completedReductivePlus` is the resulting equivalence of
augmentation quotients.

`globalNorm_local_representatives` provides a representative killed by
the norm at the induced local level. That level acts trivially on the
completed coefficient group through its defining subgroup, by the
global splitting condition. Equivariance carries the norm sum to the
norm sum in local coefficients, proving `fundamentalCompletion_normZero`.
This places the localization in `Rigid.YbarPlusTorRed` at every place,
including the real and complex places. Finally the orbit sum has finite
support and the comparison preserves zero, giving
`reductiveLatticeLocalization_support`.
