# Reduction of Clozel's transfer with the automorphic occurrence

`ClozelAutomorphicOccurrenceReductionStatement` is a proposition in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It uses the datum
`D : CentralSimpleUnitaryData E F A (r + 1)`, the Harris charts `C` and the
finiteness `[Module.Finite ℚ A]`, the variables of
`ClozelAutomorphicOccurrenceStatement`. It has no universe parameters.

The proposition concludes `ClozelAutomorphicOccurrenceStatement D C` from the
following seven premises.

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
   realization `S` and spectral presentation `P` of the given cuspidal class,
   with square-integrable supercuspidal components at the place `w` and at its
   conjugate, and irreducible admissible components at every finite place.
4. `ConjugateSelfDualSplitCentreStatement.{0}` gives trivial action of the
   positive diagonal split centre on this source.
5. `SplitPlaceConjugatePairStatement.{0, 0}` gives the two distinct conjugate
   places above the split place of the totally real field.
6. `QuasiSplitIsSplitAtStatement.{0, 0, 0}` gives the matrix algebras at
   finite places above the other places, where the datum is quasi-split.
7. `ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C` takes a
   source `S` with presentation `P` whose component at `w` is supercuspidal,
   together with a stable summand `T` with its matching at every finite place
   and at infinity. It gives a number field `K`, an embedding `j : K → ℂ`, a
   finite representation `π_f`, an algebraic representation `ρ` and a small
   level `U` with Clozel's transfer of `S.isoClass`, a nonzero vector of `π_f`
   fixed by the level of `U`, and the cohomological automorphic finite part in
   the middle degree `r` with coefficients `ρ` through `j`.

The hypotheses of `ClozelAutomorphicOccurrenceStatement` are those of the
seventh premise for the class `c` and the place `w`, with the source and
summand left to be produced: the division datum, `3 ≤ r + 1` or a second chart,
a split place `v₀` with division above it and quasi-splitness elsewhere, a
place `w` above `v₀`, and a class `c` that is regular, conjugate self-dual and
has a supercuspidal component at `w`. The conclusion is that of the seventh
premise for `c`.

## Mathematical origin

This implication combines Clozel's global transfer and involution stability
with the automorphic similitude transfer. Théorème 3.3(i) and Corollaire 3.4
on printed p. 108 treat transfer and stability. The first premise specializes
the transfer to supercuspidal components at the two division places, and the
second uses the full matching of that transfer. The local premises apply to
the division profile of Proposition 2.3(ii) on printed pp. 105–106.

The matching and stability apply to the same `T`, along with the same source
realization, spectral presentation and Hilbert completion. These data are the
input to the descent to the unitary group and the extension to the similitude
group, Proposition 4.11 on printed pp. 129–130 and the proofs of Théorèmes 5.3
and 5.7 on printed pp. 133–144, which give the transfer with its
cohomological automorphic finite part, as in (5.18) on printed p. 139 and the
CM case on p. 143. The supercuspidal component of the source at `w` is the
one given by the third premise; the component at the conjugate place is not
used by the seventh premise.

Source `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Clozel (1991), *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*](https://www.numdam.org/item/PMIHES_1991__73__97_0/).
