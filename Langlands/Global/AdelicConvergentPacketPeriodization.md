# Periodization of the shifted Eisenstein packet

`exists_convergentShiftedPacket_periodization` places the absolutely
convergent Eisenstein series on a fixed imaginary translate in
`ContinuousRationalFunctions`. It also places their spectral integral
there and identifies the latter with the periodization of the
Mellin-weighted inducing section. The section is invariant under the
rational parabolic and the adelic unipotent radical.

The proof uses the compact-uniform summable majorants for the series
at the base of the contour. The imaginary height powers have unit
norm. Rational invariance is given by reindexing the defining series.
The same summable majorants justify taking the spectral integral
inside the rational coset sum. The left invariance of the weighted
section follows from that of the section and the periodization uses
the same cosets as the defining series.

Three auxiliary statements carry the elementary steps.
`exists_continuousRationalFamily` and `exists_continuousRational` place a
jointly continuous family of rationally invariant functions, or a single
such function, in `ContinuousRationalFunctions` with the given values.
`radicalInvariant_of_parabolicQuotient` derives invariance under the
adelic points of the unipotent radical from invariance under
`parabolicQuotientSubgroup`, which contains them.

`exists_shiftedEisensteinMajorants` gives those compact-uniform
majorants beyond the regularity threshold for a moderate inducing
function. The global polynomial bound on the absolute Eisenstein
terms at the base parameter sums to a common adelic height bound
over the entire imaginary translate.

This is the passage from a compact-height test section to its
Eisenstein integral in Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, §II.1, pp. 645–647
(`moeglin-waldspurger-1989-residual-spectrum`). The module uses the
absolute convergence hypotheses explicitly, for an arbitrary
integrable spectral coefficient on the imaginary translate.
