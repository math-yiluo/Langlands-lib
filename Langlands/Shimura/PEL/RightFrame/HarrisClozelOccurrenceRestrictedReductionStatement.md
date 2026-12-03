# Reduction of Clozel's middle-degree occurrence using matching at every place

`ClozelMiddleDegreeOccurrenceRestrictedReductionStatement` is a proposition in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It uses the datum
`D : CentralSimpleUnitaryData E F A (r + 1)`, Harris charts `C`, the tower
prerequisites, the representability witness `q`, the relative dual statements
and the coarse rigidity family of `ClozelMiddleDegreeOccurrenceStatement`.
The universe parameters `wS` and `wR` are those of the derived categories in
the occurrence predicate.

The proposition concludes
`ClozelMiddleDegreeOccurrenceStatement.{wS, wR} D C preservation … hRigid`
from the following seven premises.

1. `HarrisClozelSupercuspidalGlobalJLStatement` gives a closed irreducible
   summand `T` in the canonical quotient `L²` of the division group, with
   admissible irreducible finite constituents matching one source presentation
   at every finite place and with a common irreducible Hilbert constituent at
   infinity.
2. `HarrisClozelRestrictedInvolutionStabilityStatement` gives involution
   stability of any such `T` for a conjugate self-dual source. It takes the
   division and split local transfer clauses and the infinite transfer clause
   of the first premise.
3. `ConjugateSelfDualSquareIntegrablePairStatement.{0, 0}` supplies a
   realization and spectral presentation of the given cuspidal class with
   square-integrable supercuspidal components at the two conjugate places
   and irreducible admissible components at every finite place.
4. `ConjugateSelfDualSplitCentreStatement.{0}` gives trivial action of the
   positive diagonal split centre on this source.
5. `SplitPlaceConjugatePairStatement.{0, 0}` gives the two distinct conjugate
   places above the split place of the totally real field.
6. `QuasiSplitIsSplitAtStatement.{0, 0, 0}` gives the matrix algebras at
   finite places above the other places, where the datum is quasi-split.
7. `ClozelStableDescentOccurrenceStatement.{wS, wR} D C preservation … hRigid`
   uses the stable summand and its matching to give the transfer to the
   similitude group and the degree-`r` cohomological occurrence for the
   same finite representation, coefficient system and small level.

## Mathematical origin

This implication combines Clozel's global transfer and involution stability
with stable descent. Theorem 3.3(i) and Corollary 3.4 on printed p. 108 treat
transfer and stability. The first premise specializes the transfer to
supercuspidal components at the two division places, and the second uses the
full matching of that transfer. The local premises apply to the division
profile of Proposition 2.3(ii) on printed pp. 105–106.

The matching and stability apply to the same `T`, along with the same source
realization, spectral presentation and Hilbert completion. These data are the
input to the descent and cohomological step, corresponding to Proposition 4.11
on printed pp. 129–130 and the proofs of Theorems 5.3 and 5.7 on printed
pp. 133–144. The resulting occurrence is in degree `r = (r + 1) − 1` of the
tower.

Source `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Clozel (1991), *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*](https://www.numdam.org/item/PMIHES_1991__73__97_0/).
