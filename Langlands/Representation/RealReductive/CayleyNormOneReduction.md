# Removing the central split exponent in discrete series induction

The central character in a normalized induction can be separated without changing
the number of summands. This gives a reduction of the transformed Hilbert
sum of Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups*, §§3.6–3.7, to a question about reducible inductions
on the norm-one group. The reduction here is derived from induction in stages
and the single-wall construction.

## Scope of the remaining assertion

`RealReductiveGroup.HasFineSumsAwayFromSingleWalls` asks for a finite
orthogonal sum of irreducible inductions with imaginary exponent and fine
basic data. It assumes the group equals its own norm-one subgroup, has inner
type and realizes all real points of its hull. It concerns cuspidal pairs of
positive split rank, discrete series coefficients, imaginary exponents and
reducible induction. On a topologically connected group it also assumes that
no rank-one chart satisfies the reducing test of `CayleyRankOneCriterion`.

`discreteSeriesInductionCayleyDecomposition_of_normOne` proves the full
statement **conditionally** on this assertion for the zero Levis of pairs
with central split part in groups satisfying `IsConnectedRealPoints`.
The character-square hull of such a zero Levi need not be treated as
algebraically connected. The lifting argument only uses density for the
original ambient group when recovering the singular coroot data.

## Proof

Coarsen the inducing pair at the origin. A split vector in the coarsening
commutes with everything commuting with zero, hence with the entire Lie
algebra. The reverse inclusion follows from centrality. This identifies the
outer split part and gives a full outer Levi. The original coefficient
transports to the inner pair along an equivalence respecting the matrix
realization and dagger. In particular cuspidality and the discrete series
property pass to this pair. Restriction preserves the imaginary exponent.

The zero Levi has inner type, equals its own norm-one subgroup and realizes
all real points of its hull. Irreducible inductions give singletons directly,
including the case of zero split rank where the Levi is full. In the connected
single-wall case the two fine limits are realized as inductions from a
cuspidal full Levi with exponent zero and reindexed by `Fin 2`. All remaining
cases are precisely those relegated to the hypothesis. In each case
`hasFineInductionSum_of_centralSplitPart` uses the full Levi branch of
`hasFineInductionSum_of_zeroLeviParabolic` to restore the central exponent.
Every root vanishes on the outer split part, so the chamber condition holds.

If the original group is topologically connected, projecting the split
product onto its first factor proves connectedness of the norm-one group.
Thus `reducible_and_fineInductionSum_two_of_centralSplitTest` gives a direct
application of the test on the inner pair for any imaginary central exponent.
The lifted length-two sum gives reducibility by orthogonality, and fineness
gives the required singular coroot data in the original group.
