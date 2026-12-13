# Realizing the singular translation at a prescribed parameter

`RealReductiveGroup.HasUnitaryLimitRealizations` asks for each admissible
Hilbert limit with a singular nondegenerate parameter to have the same
Harish-Chandra module, up to equivalence, as an irreducible unitary Hilbert
representation. It is a property of a fixed group and representation universe.
For connected groups the stronger
`ConnectedNondegenerateLimitTemperedRealizationStatement` implies this property
by taking Haar measure on the norm-one group and forgetting temperedness.

## Transport of the limit

`isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent` transports a limit
along an equivalence of the canonical Harish-Chandra modules. Uniqueness of
the compact and infinitesimal actions allows the canonical actions on the
source limit. Precompose its tensoring map with the inverse equivalence. The
new map is injective and intertwines both actions. Surjectivity of the inverse
equivalence leaves the range equal to the full generalized central eigenspace.
The parameters, discrete-series representation and finite factor are unchanged.

## Existence reduction

`nondegenerateLimitExistence_of_unitaryRealizations` assumes regular discrete-series
existence on the full slice and the realization property in the connected case.
A compact Cartan makes the norm-one subgroup the whole group. Adding $2\rho$
gives a regular Harish-Chandra parameter, so the first input supplies the
regular representation. The finite factor of lowest weight $-2\rho$ and the
central character at the original parameter give an admissible Hilbert limit
by `exists_admissibleLimitOfDiscreteSeries_of_two_rho`. The second input and
the transport theorem then give an irreducible unitary limit at the prescribed
parameter. The rank-one version requires the two inputs only under the split-rank
bound. Neither version proves these inputs.
