# Comparing the cuspidal summands with refined standard modules

`VoganCuspidalComparisonStatement` concerns a real reductive group with connected
real points and cuspidal data $(P,\delta,\nu)$ in the sense of
`IsVoganCuspidalRepresentation`, with arbitrary complex split exponent $\nu$.
Take any choice of stages for the negative real exponent and any finite
orthogonal decomposition of the intermediate unitary induction satisfying
`CuspidalInductionSummands`. Form the full principal series with the parabolic
specified by those stages. Also induce each intermediate summand to the ambient
group with the refining exponent.

For every Vogan character giving these cuspidal data, the canonical modules of
smooth compact-finite vectors in the full series and the individual inductions
are to form a refined standard decomposition. This includes the cohomological
induction identifications, the direct sum, and the multiplicity and orbit
conditions on transferred compact types in `Vogan.RefinedStandard`.

This is a derived formulation of the comparison in Vogan, *Representations of
Real Reductive Lie Groups* (1981), §6.6, Theorems 6.6.14–15, pp. 419–421.
It fixes the concrete pair modules and keeps the intermediate indexing instead
of allowing a choice of equivalent models and a bijection of indices. It also
requires the comparison for every admissible choice of summands. The assertion
is stronger in this respect than the comparison clause of
`RefinedStandardInductionStatement`.
