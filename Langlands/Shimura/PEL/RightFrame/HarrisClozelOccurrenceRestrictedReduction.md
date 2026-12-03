# Proof of the occurrence reduction using matching at every place

The theorem `clozelMiddleDegreeOccurrenceRestrictedReduction` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
[`ClozelMiddleDegreeOccurrenceRestrictedReductionStatement`](HarrisClozelOccurrenceRestrictedReductionStatement.md)
at universes `wS` and `wR`.

1. Apply `ConjugateSelfDualSquareIntegrablePairStatement` to the cuspidal class
   `c` and its supercuspidal place `w`. It supplies a realization `S`, a
   spectral presentation `P`, and square-integrable supercuspidal components
   at `w` and its conjugate `Harris.conjPlace F w`. Transport regular highest
   weight and conjugate self-duality to `S.isoClass` using `S.isoClass = c`.
2. Obtain the unitary central character from
   `Harris.conjugateSelfDualUnitaryCentralCharacter`. Use
   `memLp_cuspidal_toQuotient_band` to construct the form `b` by
   `OperatorDeterminantSlice.unitaryForm`, and `unitaryForm_inner` to identify
   it with the band inner product. The quotient action uses
   `centralSplitTorusCharacter` and `FiniteAlgebraUnits.isConnectedReductive`.
   The `E`-algebra structure on the adeles of `F` comes from `Algebra.compHom`
   along `E → F`, with the resulting scalar tower.
3. Use `SplitPlaceConjugatePairStatement` at `v₀` to identify the two
   distinct conjugate division places. For any other finite place `p` of
   `F`, `p.under (𝓞 E)` differs from `v₀`. The datum is quasi-split there,
   so `QuasiSplitIsSplitAtStatement` supplies a matrix chart at `p`. With
   this profile and the trivial split-centre action of `S`, the global
   transfer gives a closed irreducible summand `T` and its finite and
   infinite matching.
4. Apply restricted involution stability with the same datum, `S`, `P`,
   character and band form, the same `T`, and the matching just obtained.
   The finite matching includes the division local transfer at the two
   conjugate places and the split local transfer everywhere else. The
   infinite transfer gives the common archimedean Hilbert constituent.
5. Apply stable descent to `S`, `P` and `T` with all the matching and the
   resulting stability. The output supplies the similitude transfer and
   the degree-`r` cohomological occurrence for the same finite
   representation, coefficient system and level. Rewrite using
   `S.isoClass = c` to obtain the conclusion for the original class.

The source locations for global transfer, involution stability and
the cohomological descent are recorded with the
[reduction statement](HarrisClozelOccurrenceRestrictedReductionStatement.md).
