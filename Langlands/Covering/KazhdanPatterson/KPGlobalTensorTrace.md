# Nonzero cuspidal trace with fixed finite factors

`Langlands.TraceFormula.kpGlobalTensorTrace` proves `KPGlobalTensorTraceStatement`.
Work over a number field in `Type`, with $n>0$, `ParabolicDynamicStatement`,
connected reductivity of the general linear group scheme, the split central
torus data for the positive quotient, and right invariance of Haar measure on
the norm-one group as in the statement.

Fix a finite set $S$ of finite places and local Schwartz–Bruhat functions
$\Phi_v$ for $v\in S$. Assume the following conditions.

* One factor has vanishing constant terms.
* Each factor vanishes unless the determinant has completion norm one.
* For each $v\in S$, every regular elliptic element sufficiently close to one
  has nonzero orbital integral against $\Phi_v$ for each compatible choice
  of measures. `KPMatrixOrbitalNonvanishing` expresses this in matrix coordinates.

Some smooth compactly supported archimedean kernel then gives a full test
with trace class integrated action on the positive quotient, image contained
in the cuspidal submodule, and nonzero operator trace. The finite tensor uses
exactly $S$, with the integral subgroup indicator away from $S$.

## Derivation

The argument adapts the nonvanishing proof of
`GeneralLinearDiscreteSeriesGlobalTest` to a fixed set of finite places.
`KazhdanPatterson.kpRegularRationalOrbit` gives a determinant-one rational
matrix regular elliptic at each prescribed place, in the given range of
orbital nonvanishing, and integral with integral inverse elsewhere.
Regular ellipticity at the cuspidal place implies rational regular
semisimplicity. `kpNormOneTensor` and `kpArchimedeanOrbitIsolation` give a
nonnegative archimedean kernel positive at the rational point and isolating
its rational class after positive averaging.

`kpCuspidalTensorTraceClass` supplies integrability, trace class and cuspidal
image. The commuting centralizer gives compatible geometric measures, and
`kpSingleRationalOrbitTrace` reduces the trace to the corresponding rational
centralizer volume times a single orbital integral.

For nonvanishing, `kpBumpTensor` first uses indicators of integral subgroup
cosets containing the chosen local matrices. This test is nonnegative and
positive at the rational point. The elliptic centralizer theorem gives
orbital integrability, so the positive average has nonzero orbital integral.
`localOrbitalNonvanishingAt_of_matrix` transports the local assumptions to
group-scheme points. `kpFinitePlaceOrbital` replaces the coset indicators
by the prescribed factors at the same geometric measures. The resulting
orbital integral is nonzero, and the rational volume is finite and positive,
which proves the trace assertion.
