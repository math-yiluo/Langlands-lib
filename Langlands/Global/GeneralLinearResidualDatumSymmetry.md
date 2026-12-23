# Symmetry at a repeated exponent

`datumStabilizer L s` consists of the permutations preserving both the
labels and the exponents at each position. `datumOrbitSum L s f` sums the
values of $f$ after precomposing its argument by each such permutation,
counting every group element once.

The construction serves to apply `HasSymmetricWallZeros.local_bound` to
numerators that vanish on equality walls but may themselves lack symmetry.
Suppose $f$ is holomorphic on an open neighbourhood of $s$ and vanishes
there whenever two coordinates agree at a pair in `matchedEqualPairs L s`.
Then `datumOrbitSum_local_bound` bounds the orbit sum near $s$ by a constant
times $\|z-s\|^{2m}$, where $m$ is the number of those pairs. To prove it,
intersect the preimages of the neighbourhood under the finite group. On
this open set every summand still vanishes on each listed wall, since the
inverse permutation takes its pair to another listed pair up to reversal.
Left multiplication reindexes the sum, proving invariance under every
listed transposition. The double-zero bound applies.

If the real parts of $s$ are nonincreasing, `matchedUnitProduct_comp`
shows the product of matched unit denominators is unchanged as well. The
unit difference itself forces the index ordering. Two more identities
handle the height tests in the Gram calculation. `heightConcentration_comp`
reindexes both the sum in the exponential and the product for any
permutation fixing $s$. Thus `heightConcentration_reflected` gives the same
value for any two permutations carrying the reflected exponent to $s$.
