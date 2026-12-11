# Normalized split exponents on ordinary parabolic coinvariants

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV,
Lemmas 3.3–3.4, printed pp. 81–83, use the finite set of normalized
exponents on minimal nilradical coinvariants. A split element \(H\)
acts on the scalar quotient for \(\nu\) by \(\nu(H)+\rho(H)\).

`GKModule.splitCharacterRelations` is the sum of the images of the
split actions minus those scalars. A map out of the coinvariants
intertwines the normalized character exactly when it kills these
relations. The spectrum `GKModule.splitCoinvariantExponents`
consists of the exponents with a nonzero quotient by the relations.

`GKModule.splitCoinvariantSpectrum` proves that this spectrum is
finite when the ordinary coinvariants are finite-dimensional.
An exponent in the spectrum yields a nonzero functional that
annihilates its relations. Its values shifted by \(\rho\) on a
split basis must then be eigenvalues of the corresponding dual
endomorphisms. Finiteness of the individual eigenvalue sets bounds
the number of possible tuples. For a minimal pair with nonzero
coinvariants, the scalar action on a maximal invariant quotient
gives an exponent after subtracting \(\rho\).
