# Proof of the reduction of Clozel's transfer with the middle-degree occurrence

The theorem `clozelMiddleDegreeOccurrenceReduction` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
[`ClozelMiddleDegreeOccurrenceReductionStatement`](HarrisClozelOccurrenceReductionStatement.md)
at the derived-category universes `wS` and `wR`. The seven inputs are the global
Jacquet–Langlands transfer, involution stability, the square-integrable conjugate
pair, triviality on the split centre, the split-place conjugate pair, splitting
at the quasi-split completions, and stable descent with the occurrence.

## Proof

1. Apply `Harris.ConjugateSelfDualSquareIntegrablePairStatement` to the cuspidal
   class `c` and its supercuspidal place `w`. It supplies a realization `S`, a
   spectral presentation `P`, and the square-integrable and supercuspidal
   components at `w` and `Harris.conjPlace F w`. The equality `S.isoClass = c`
   transfers regular highest weight and conjugate self-duality to `S.isoClass`.
2. Obtain the unitary central character of `S` from
   `Harris.conjugateSelfDualUnitaryCentralCharacter`. Apply
   `OperatorDeterminantSlice.unitaryForm` with `memLp_cuspidal_toQuotient_band`,
   and use `OperatorDeterminantSlice.unitaryForm_inner` to identify the resulting
   form with the band inner product. The quotient action uses
   `centralSplitTorusCharacter` and `FiniteAlgebraUnits.isConnectedReductive`
   for the unit group of the central simple algebra. The adelic scalar tower
   comes from `Algebra.compHom` along `E → F` and `IsScalarTower.of_algebraMap_eq`.
3. Use `SplitPlaceConjugatePairStatement` to see that `w` and its conjugate
   are distinct and exhaust the places above `v₀`. For any other finite place
   `p` of `F`, `p.under (𝓞 E)` differs from `v₀`. The datum is quasi-split at
   this place below `p`, so `QuasiSplitIsSplitAtStatement` supplies a matrix
   chart at `p`. Together with the two division completions and the trivial
   split-centre action of `S`, these facts allow the global transfer to produce
   an irreducible closed summand `T` with all the finite and infinite matches.
4. For involution stability take the exceptional finset to be the two division
   places. At each place outside it, the finite matching data give
   `IsFiniteConstituent` using the irreducibility, admissibility and injective
   intertwining map of the local factor. The same matching data give the
   split local transfer there. Involution stability now applies to `T`.
5. Apply stable descent to `S`, `P`, and `T` with all the matching data and the
   stability just established. Its output includes the middle-degree occurrence
   for the same finite representation, coefficient system and level as the
   similitude transfer. Rewrite `c` using `S.isoClass = c` to get the required
   transfer and occurrence.

## Source

The composition follows L. Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991).
Théorème 3.3(i) and Corollaire 3.4 on printed p. 108 give the global transfer
and involution stability. Proposition 4.11 on printed pp. 129–130 concerns
stable descent, and the proofs of Théorèmes 5.3 and 5.7 on printed pp. 133–144
relate the transfer to the cohomology. The reduction uses the one-place
division profile of Proposition 2.3(ii) on printed pp. 105–106 through the
published hypotheses.
