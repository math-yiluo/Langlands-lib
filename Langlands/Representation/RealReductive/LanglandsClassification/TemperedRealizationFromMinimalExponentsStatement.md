# Tempered Hilbert realizations from ordinary minimal exponents

`TemperedRealizationFromMinimalExponentsStatement` concerns an irreducible
admissible Harish-Chandra module of a group of inner type and a minimal
parabolic pair. It assumes that the real parts of its normalized split
exponents on the ordinary nilradical coinvariants are nonnegative on the
closed positive chamber. It gives an irreducible Hilbert representation
whose canonical Harish-Chandra module is equivalent to the given module.
The representation is unitary on the zero group, and its compact-finite
coefficients there lie in \(L^p\) for each \(p>2\) for a Haar measure.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.3.1,
printed p. 81, considers the split exponents on the ordinary quotient by
the nilradical. The scalar quotients for the commuting split operators
give the same characters on a finite-dimensional quotient as the joint
generalized eigenspaces. The normalization in `splitCoinvariantExponents`
subtracts the minimal half-sum of roots. Thus nonnegativity in the closed
chamber expresses the exponent condition of IV.3.7(2), printed pp. 83–84.

The realization route comes from the summand of imaginary-parameter
induction from discrete series in IV.3.5 and IV.3.7(3), printed pp. 83–84.
The bound by the spherical function in the proof of IV.3.7, together with
its \(L^{2+\varepsilon}\) integrability, gives the coefficient condition
used by `IsTempered`. Knapp, *Representation Theory of Semisimple
Groups* (1986), §VII.11, printed p. 198, gives this integrability form of
temperedness. An irreducible Harish-Chandra module is countably generated
as a complex vector space, so its Hilbert realization can be taken as
the completion of a countable-dimensional space in the Hilbert carrier
universe.
