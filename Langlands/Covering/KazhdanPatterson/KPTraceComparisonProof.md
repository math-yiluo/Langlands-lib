# The spectral comparison at a finite set of finite places

`kpTraceComparison` proves `KPTraceComparisonStatement`, the formulation of
Flicker and Kazhdan, *Metaplectic correspondence* (1986), §20, (20.1),
pp. 85–86, with the local Haar measures specified in the statement.

The proof applies `KPTraceTransferInputs.comparison` to the conjunction of
two transfer theorems. `kpSphericalOrbitalTransfer` gives orbital transfer
for spherical functions at the tame finite places. `kpTraceArchPowers`
supplies matched convolution powers at infinity with nonzero action on
the given spherical cuspidal representation.

The reduction chooses compatible central characters and realizes the
local tests as adelic tensors. With the two transfer results,
`MatchedPowers.comparison` identifies the outside lifts and obtains the
finite trace identity. The nonzero scalar \(C\), the genuine discrete
subspaces and their local components are fixed before the test functions
at \(V\) vary. For every pair of families satisfying the matching and
vanishing conditions and the supercusp condition, the products of the
covering traces form a summable family. Its sum multiplied by \(C\)
equals the product of the linear traces.
