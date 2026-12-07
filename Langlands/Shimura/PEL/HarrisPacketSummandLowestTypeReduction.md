# The Harris summand cohomology from the lowest compact type

Module `Langlands.Shimura.PEL.HarrisPacketSummandLowestTypeReduction`.

The main theorem `Langlands.Shimura.KottwitzReal.harrisPacketSummandCohomology_of_lowestKType`
proves the implication

`Langlands.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement D C coeff →
HarrisPacketSummandCohomologyStatement D C coeff`:

Borel–Wallach II.5.2 for an irreducible summand `S` of a member of the Harris discrete-series
packet (its lowest compact type, with multiplicity one, and the bound on all other compact types)
implies that the relative Lie algebra cohomology of `S` with coefficients in `ξ` has dimension `1`
in degree `n − 1` and `0` in every other degree (Borel–Wallach II.5.3, in the form used by Kottwitz
1992, p. 659). This file proves the implication and does not prove the lowest compact type
statement.

## Auxiliary results

- `Langlands.Shimura.harrisPositiveNoncompactRootSum_eq`: the sum `2ρ_n(c)` of the positive
  noncompact roots in the matrix-unit description (`Bridge.harrisPositiveNoncompactRootSum`) equals
  the sum indexed by the off-block coordinates of the tangent quotient
  (`harrisUnitaryPositiveNoncompactRootSum`) at the distinguished factor and vanishes elsewhere.
- `Langlands.Archimedean.Kostant.pairing_eq_of_isProductHighestWeightVectorFor`: in an irreducible
  representation two highest weight vectors for a regular grading have the same integral pairing
  with the grading (`productDiagonalGrading_eigenspaces`).
- `hasDerivAt_harrisPacketSummandCompact`, `isFiniteVector_harrisPacketSummandCompact`: on a
  stable summand `S`, the action of the compact group `K_c` (through
  `harrisPacketUnitaryPairInclusion`) is differentiated by the action of `𝔨` along tangent curves,
  and every vector is `K_c`-finite (from the `(𝔤, K_∞)`-module structure of the packet member and
  `isTangent_actualUnitaryPairInclusion`).
- `mem_harrisCompactHighestWeightSpace_iff`: the space `harrisCompactHighestWeightSpace` of the
  statement consists of the highest weight vectors `IsHarrisCompactHighest` for `𝔨`.

## Proof of the main theorem

The comparison theorem `exists_harrisPacketSummandCohomology_finrank_of_compactTypeMatch` reduces
the cohomology formula to `HarrisPacketSummandCompactTypeMatch c m` for a grading `c` injective at
every place, with `m` the top tangent weight plus the pairing `l` of the highest weight of `ξ^∨`.
The lowest-type statement supplies such a `c`; the pairing `l` agrees with that of
`exists_harrisPacketCoefficientDualCircle_topWeight` by the uniqueness lemma above. With
`μ₀ = ν + 2ρ_n(c)`, the bridge lemma gives `∑ μ₀ c = m`.

- The summand side: the lowest-type statement gives a line of highest weight vectors of weight
  `μ₀` and the bound on all highest weights, so `harrisLowestCompactType` produces the irreducible
  finite-dimensional type `T` with a line at circle weight `m` and larger circle weights on every
  other irreducible type.
- The source side, in the coordinate model of the compact source in degree `n − 1`: the root
  vector of `exists_harrisPacketSummandCochainSourceModel_vector` has weight `μ₀`, the model has a
  line at `m` and nothing above (`harrisPacketSummandCochainSourceModel_topWeight`), so the root
  vector is a highest weight vector of weight `μ₀`
  (`isHarrisCompactHighest_harrisPacketSummandCochainSourceModel`) and generates an irreducible
  subrepresentation `U'` (`isAtom_orbitSpan_of_circleWeightSpace_finrank_eq_one`, using
  semisimplicity of the model).
- `nonempty_equiv_of_isHarrisCompactHighest` gives `U' ≅ T`, and
  `exists_harrisPacketSummandCochainSource_equiv_model` pulls `U'` back to a subrepresentation `U`
  of the compact source with `U ≅ U'`. This is the matching required by
  `HarrisPacketSummandCompactTypeMatch`.

## Sources

Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups*, second edition (2000), II.5.2–5.3, printed pp. 40–41: the lowest `K`-type and its use in
the proof of II.5.3 (b). Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties* (1992), printed p. 659: the form of the cohomology statement for the Harris summands.
