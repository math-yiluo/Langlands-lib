# Nonstandard transfer of the Lie algebra unit from two comparison theorems

`NonstandardUnitApplicationStatement` states the implication giving
Waldspurger's nonstandard unit transfer in *L’endoscopie tordue n’est pas si
tordue*, §4.10, in characteristic zero. It has exactly two premises, both
specialized to universe zero.

* `Langlands.Ngo.NonstandardStatement` expresses Ngô's Théorème 1.12.7 for
  every `LocalPair`, with the matching centralizer measures in
  `MatchedLieIntegrals`.
* `Weighted.WeightedFacetIndependenceStatement` compares the weighted facet
  terms across fields for integral regular parameters with the same graded
  toral label and corresponding rational indices. It includes the good
  characteristic and rank conditions, as well as the hyperspecial mass and
  compact subgroup factors.

The conclusion is [`NonstandardUnitStatement`](UnitTransfer.md). For each
rank bound \(n\) one bound \(N\) works for all the triples in the statement
over fields of residue characteristic \(p>N\). The scales must be positive
and have numerator and denominator prime to \(p\). The first hyperspecial
Lie lattice indicator transfers to the second with each ambient hyperspecial
subgroup of mass one. At a regular toral point with nonempty rational
classes on both sides, `LeviTriple.Matches` requires existence of matched
measure families and, for every such choice, absolute convergence and
equality of the unnormalized stable orbital integrals.

The implication comes from combining the stable sum reduction and the
assembly in [UnitTransferReduction](UnitTransferReduction.md). The assembly
preserves the bound on residue characteristic. Its extra inputs concern
the existence of matched families and convergence for general triples.
They do not enter as hypotheses of `NonstandardUnitApplicationStatement`.
For §4.11(f) the implication applies once the induced triple, models,
rank bounds and unit conditions have been supplied. This module states
the implication and gives no construction of those induced data.
