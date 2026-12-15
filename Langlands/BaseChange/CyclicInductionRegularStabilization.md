# Stabilization for tests with regular support

`CyclicInductionRegularStabilization` allows a sequence of Schwartz–Bruhat
tests on a positive rank general linear group over a characteristic-zero
nonarchimedean local field to have arbitrary regular semisimple support.
Assume their regular semisimple orbital integrals vanish outside the regular
elliptic subset of determinant degree zero, and all discrete series traces
tend to zero. At an element in that subset where orbital integrals stabilize
on a common neighborhood, the stabilized value vanishes for every compatible
choice of centralizer and quotient measures.

The proof `cyclicInductionRegularStabilization` restricts each test to this
subset. The restriction by zero is locally constant because ellipticity and
determinant degree are locally constant on the regular set, and near a zero
of the original test it is identically zero. Its support remains inside the
original compact support. Conjugation preserves the subset. On orbits inside,
the difference of the two tests is identically zero. On other regular orbits,
the difference agrees with the original test and hence has orbital integral
zero by hypothesis. Thus `traceVanishingOfOrbitalIntegrals` gives the same
traces for the restricted tests. The stabilized orbital integrals agree on
a neighborhood of the element, so `cyclicInductionOrbitalStabilization`
applies.
