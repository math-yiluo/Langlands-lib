# Proof of the reduction of Clozel's transfer with the automorphic occurrence

The theorem `clozelAutomorphicOccurrenceReduction` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
[`ClozelAutomorphicOccurrenceReductionStatement`](HarrisClozelAutomorphicOccurrenceReductionStatement.md)
`D C` for every datum `D` and charts `C`. It has no universe parameters.

The proof introduces the seven premises and then the hypotheses of
`ClozelAutomorphicOccurrenceStatement`: the compactness of the adele quotient
of `F`, the division datum, the signature condition, the split place `v₀`
with division above it and quasi-splitness elsewhere, the class `c` and the
place `w` above `v₀` at which `c` is regular, conjugate self-dual and has a
supercuspidal component.

1. Apply `ConjugateSelfDualSquareIntegrablePairStatement` to `c` and `w`. It
   supplies a realization `S`, a spectral presentation `P` with
   `S.isoClass = c`, irreducible admissible components of `P` at every finite
   place, and square-integrable supercuspidal components at `w` and at its
   conjugate `Harris.conjPlace F w`. Transport regular highest weight and
   conjugate self-duality to `S.isoClass` along `S.isoClass = c`.
2. Obtain the unitary central character from
   `Harris.conjugateSelfDualUnitaryCentralCharacter`. Use
   `memLp_cuspidal_toQuotient_band` to construct the form `b` by
   `OperatorDeterminantSlice.unitaryForm`, and `unitaryForm_inner` to identify
   it with the band inner product. The quotient action uses
   `centralSplitTorusCharacter` and `FiniteAlgebraUnits.isConnectedReductive`.
   The `E`-algebra structure on the adeles of `F` comes from `Algebra.compHom`
   along `E → F`, with the resulting scalar tower.
3. Use `SplitPlaceConjugatePairStatement` at `v₀` to obtain the two distinct
   conjugate places above `v₀`. For any other finite place `p` of `F`,
   `p.under (𝓞 E)` differs from `v₀`. The datum is quasi-split there, so
   `QuasiSplitIsSplitAtStatement` supplies a matrix chart at `p`. With this
   profile and the trivial split-centre action on `S` from
   `ConjugateSelfDualSplitCentreStatement`, the supercuspidal global transfer
   gives a closed irreducible summand `T` and its finite and infinite
   matching.
4. Apply restricted involution stability with the same datum, `S`, `P`,
   character and band form, the same `T`, and the matching just obtained.
   The finite matching includes the division local transfer at the two
   conjugate places and the split local transfer everywhere else. The
   infinite transfer gives the common archimedean Hilbert constituent.
5. Apply `ClozelAutomorphicSimilitudeTransferSupercuspidalStatement` with the
   compactness, the adelic algebra and scalar tower of step 2, the hypotheses
   on `v₀`, and then `S`, `P`, `w`, the regularity and conjugate self-duality
   of `S.isoClass`, the components of `P` at every finite place, and the
   supercuspidal component of `P` at `w` from step 1. The component at the
   conjugate place is not used here. Continue with the character and band
   form of step 2 and with `T`, its matching and its stability. The output is
   a number field `K`, an embedding `j`, a finite representation `π_f`, an
   algebraic representation `ρ` and a small level `U` with the transfer of
   `S.isoClass`, a nonzero fixed vector and the cohomological automorphic
   finite part. Rewrite along `S.isoClass = c` to obtain the conclusion for
   the original class.

The large arguments in steps 4 and 5 are elaborated with `with_reducible`,
which keeps the division group from being unfolded.

The source locations for global transfer, involution stability and the
automorphic similitude transfer are recorded with the
[reduction statement](HarrisClozelAutomorphicOccurrenceReductionStatement.md).
