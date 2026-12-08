# Bounding the Eisenstein terms on a lifted subgroup orbit

For covering Eisenstein data with an invariant inducing function of
moderate growth, `coverConstantTermOrbitBound` gives a regularity
threshold for the spectral parameter. For each sufficiently regular
parameter, each compatibly lifted closed subgroup whose rational
quotient is compact, and each argument of the covering, the sum of
the absolute values of the Eisenstein terms is bounded on the entire
lifted orbit of that argument.

The compact rational quotient has a compact set of representatives.
Apply `coverEisensteinAbsoluteConvergence` to the image of this set
under the subgroup lift and right translation by the given argument.
This gives a summable majorant for the terms there. Every subgroup
point has a rational left translate in the compact set. Compatibility
with the rational splitting makes that translation a lifted rational
translation, and right multiplication reindexes the source rational
cosets without changing the sum of absolute values. The sum of the
majorant gives the bound on the whole orbit.

This is the compact representative argument needed for Bruhat unfolding
in the proof of Bernstein–Lapid (6.17), with the regular-parameter
convergence estimate of §2.2.
