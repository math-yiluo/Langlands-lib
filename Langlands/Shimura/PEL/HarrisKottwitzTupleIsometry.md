# Isometric period coordinates of a Harris tuple

`CrystalPeriod.tupleIsometry` identifies the regular representation with the descended dual of a Harris tuple by an equivariant isometry. A vector belongs to the reference lattice exactly when its image belongs to the integral period lattice.

This construction assumes a hyperspecial level, the geometric and completed order charts and compatible residue map, unramifiedness, and an algebraically closed residue field algebraic over the prime field. The period data consist of a commuting endomorphism, a Witt basis satisfying the period equation, the fixed field and intersection properties, Weil duality, alternation and a descended form for the polarization normalized by a Witt unit.

The proof applies `liftPeriodIsometry` with the generator from `tupleGenerator`. The rank equality follows from `HarrisTaylor.harris_algebra_finrank` and the height of the divisible group. The polarization numerator gives rational invertibility, the prime-to-`p` condition gives integral self-duality by `frameOperator_selfDual`, and rational Rosati compatibility gives adjunction on the full algebra.
