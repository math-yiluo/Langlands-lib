# Absolute convergence of nilpotent orbital integrals

`lieAlgebraNilpotentOrbitalConvergence` proves
`LieAlgebraNilpotentOrbitalConvergenceStatement` for the unit group of a
finite-dimensional semisimple algebra over a nonarchimedean local field
of characteristic zero. The field and algebra universes are independent.
The argument covers finite products and nonsplit simple factors.

For a nilpotent \(N\), choose compatible quotient measure data with
`exists_compatibleOrbitalMeasure`. The unit group and the unit centralizer
of \(N\) are unimodular. This gives two-sided Haar measures and a Borel
measure on the left stabilizer quotient.

Split the flag of left kernels of right multiplication by \(N^k\) using
idempotents in a compact order. Let \(P\) be the group of units preserving
the flag, and let \(V\) be the subspace that strictly lowers the flag. The
quotient \(P\backslash A^\times\) is compact by
`compactSpace_kernelFlagQuotient`. The \(P\)-orbit of \(N\) is open in \(V\)
by the commutator submersion. Additive Haar restricted to that open orbit
transforms under inverse conjugation by the modular character of \(P\),
as proved by `map_kernelFlagOrbitHaar`.

`orbitalIntegralConverges_of_cocompactSlice` uses these facts to construct
a nonzero invariant measure carried by the orbit and finite on compact
subsets of the ambient algebra. It compares this measure to the compatible
quotient measure by uniqueness up to positive scale. Compact support of
Schwartz–Bruhat functions then gives the required absolute convergence.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (1999), §3.1, invokes Deligne and Ranga Rao for this convergence.
Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*
(2005), §3.3, pp. 407–408, outlines that proof. It reduces to nilpotent
orbits and shows that the invariant volume form on a nilpotent orbit
extends to a desingularization of the orbit closure. That
desingularization is constructed from \(\mathfrak{sl}_2\)-triples. The
argument here uses no \(\mathfrak{sl}_2\)-triples and constructs no
desingularization. It works directly with the kernel flag subgroup \(P\)
of the associative algebra, the compact quotient \(P\backslash A^\times\)
and the open \(P\)-orbit of \(N\) in \(V\).
