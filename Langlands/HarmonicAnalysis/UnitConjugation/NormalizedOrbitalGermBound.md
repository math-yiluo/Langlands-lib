# Propagating orbital bounds toward zero

`NearZeroNormalizedOrbitalBoundStatement` says that each Schwartz–Bruhat test has a bounded
weighted evaluation on the nonzero parameters in some ball at zero. The theorem
`nearZeroNormalizedOrbitalBound` applies to a family of invariant distributions supported
on the orbit closures of their parameters. The parameter set is invariant under a fixed
contracting square dilation, and the family transforms by dilation of tests. The weight
is nonnegative on the parameter set and transforms by a nonnegative degree for the same
dilation. The theorem assumes compatible homogeneity of every nilpotent orbital distribution,
with its degree bounded by the weight's degree, and bounded weighted values on annuli.

Choose the dual tests of the nilpotent germ expansion. Apply that expansion to the given
test and to the finitely many dilated dual tests on a common ball. Biorthogonality and
nilpotent homogeneity show that the value on each dual test scales by its own exponent.
After multiplying by the weight, the resulting factor is a nonnegative power of a number
at most one. Each point of the punctured ball is a nonnegative power of the dilation
applied to a point in the defining annulus by `exists_pow_smul_from_annulus`. Iteration propagates the annulus bounds on
the dual tests, and the original germ expansion bounds the given test.

The homogeneity argument follows Robert E. Kottwitz, *Harmonic analysis on reductive p-adic
groups and Lie algebras*, Clay Mathematics Proceedings 4 (2005), §§17.5–17.8, pp. 461–462.
The proof uses a single contracting square dilation and the finite-test germ formula for
left-regular characteristic coefficients of the associative algebra.
