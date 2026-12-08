# Finite Hecke trace of an automorphic spectral summand

Take an irreducible real constituent in the finite-level part of an
adelic summand. Its level multiplicity module is identified with the
level-fixed vectors in the full multiplicity module by
`multiplicitySpace_inf_levelFixed`. Under this identification the
compression of the integrated finite test acts by the normalized finite
Hecke coset sum. Its linear trace equals the full multiplicity trace.

The automorphic and compact-finite smooth summands have isomorphic
relative cohomology with the character part of the algebraic
coefficient. The smooth summand has a tensor model consisting of the
compact-finite real constituent and the finite-level multiplicity module.
In the Hilbert realization both finite Hecke maps are induced by the
same coset sum. The tensor equivalence transports this sum to the
multiplicity factor, and injectivity of the smooth realization gives the
commuting coefficient comparison.

`cmHarrisAutomorphicSpectralSummand_heckeTrace_eq_mul` uses this comparison
to compute the degreewise trace. If the coefficient representation has
real central character \(\chi\), its character part for the inverse of
the automorphic positive-scalar character is the full complexified
coefficient. The trace is the relative cohomology dimension of the real
constituent with those coefficients times the multiplicity trace.
