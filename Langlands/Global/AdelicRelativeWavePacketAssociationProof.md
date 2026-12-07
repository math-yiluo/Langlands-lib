# Relative wave packets for associate parabolics

`Langlands.Global.relativeWavePacketAssociation` proves
`RelativeWavePacketAssociationStatement` from `Langlands.Global.AdelicSpectralDecompositionReduction`.
Take a connected reductive group `G` over a number field `F`, a maximal compact subgroup `K` of
`G(𝔸)` and a minimal parabolic `p₀` with `IsIwasawaCompact p₀ K`. Let `P = M U` and `Q = M' V`
be presented standard parabolics above `p₀`. Let `w` be a rational point and `c : M' → M` with
`IsWeylConjugation p l q l' w c`, so that `w M w⁻¹ = M'`. Let `Θ` be a relative wave packet of
`P`, that is, a function on `G(𝔸)` with `IsRelativeWavePacket` for `P`. Then every class
`f ∈ L²([G])` (for `RestrictionSplitCentre.canonicalMeasure F G`) with `f = Θ ∘ out` almost
everywhere lies in `parabolicSpectrum` for `Q`, the closed span in `L²([G])` of the classes of
the relative wave packets of `Q` (Getz–Hahn's `L²_Q([G])`).

The statement is one-way, from `P` to `Q`. `spectralDecomposition_of_reduction` applies it in both
directions, the second time to the conjugation `isWeylConjugation_symm`. Since the closure of a
span is the smallest closed submodule containing it, it obtains both inclusions of the closed
spans. So associate parabolics have the same `parabolicSpectrum`: Arthur 2005, Theorem 7.2(a) and the
functional equation (7.3) (pp. 33–35); Lapid 2011, §2 (pp. 311–312); Getz–Hahn 2024, §10.5
((10.22)–(10.24), pp. 281–282).

## Proof

The Lean proof applies the reduction `relativeWavePacketAssociation_of_inputs`, which proves
`RelativeWavePacketAssociationReductionStatement`, to three Library theorems:

1. `eisensteinFunctionalEquation.{0}` proves `EisensteinFunctionalEquationStatement.{0}`, the
   functional equation `E(M(w, λ)φ, wλ) = E(φ, λ)` of the continued Eisenstein series
   (Arthur 2005, (7.3)).
2. `intertwiningSquareIntegrableExpansion` (in `LocalWavePacketMainTermLimitProof`) proves
   `IntertwiningSquareIntegrableExpansionStatement`. It expands `M(w, λ)φ` as a finite
   combination of square-integrable target vectors, with coefficients holomorphic near the
   imaginary axis. This is the finite-dimensionality that Lapid 2011, §2 records.
3. The middle component of `eisensteinTruncationImaginaryInputs_of_uniformAsymptotics`,
   applied to `localTruncatedEisensteinFamilyUniformAsymptotics`, proves
   `EisensteinImaginaryContinuationStatement`: the continued target Eisenstein series have a
   common domain of holomorphy that contains the imaginary axis.

Inside its proof, the reduction transports the packet. It restricts the real Weyl map to an
equivalence of relative parameter spaces and composes the source chart with it. The functional
equation then rewrites each source Eisenstein integral as a finite sum of target Eisenstein
integrals with smooth compactly supported coefficients. So `Θ` itself is a relative wave packet
of `Q`, and its class lies in the spanning set of `parabolicSpectrum` (see the Markdown of
`AdelicRelativeWavePacketAssociationReduction`). That intermediate fact is not exported:
`relativeWavePacketAssociation` gives only the membership in `parabolicSpectrum`.

### Continuation to the imaginary axis

The theorem `localTruncatedEisensteinFamilyUniformAsymptotics` proves
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, Lapid's Proposition 1 for
holomorphic families of Eisenstein series, uniformly in the central parameter. Inside
`eisensteinTruncationImaginaryInputs_of_uniformAsymptotics` the Library derives the imaginary
continuation from it in these steps.

- `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` and
  `localWavePacketInnerProduct_of_standardInputs` give `LocalWavePacketInnerProductStatement`,
  the inner product formula for smooth Eisenstein wave packets. Its other inputs are
  `wavePacketMainTermLimit`, `eisensteinPointwiseContinuation`, `eisensteinJointRootHyperplane`,
  `intertwiningSquareIntegrableExpansion` and `truncatedWavePacketStandardization`.
- `localWavePacketNormBoundReduction` with `intertwiningSquareIntegrableExpansion`,
  `intertwiningImaginaryUnitarity` and `inducedInnerProductGram` turns the formula into
  `LocalWavePacketNormBoundStatement`, an `L²` bound for wave packets in terms of their
  coefficients. `boundedWavePacketNormBound_of_local` with `inducedInnerProductSesquilinear`
  passes to bounded packets.
- `eisensteinImaginaryAxisHolomorphyReduction` with `eisensteinJointRootHyperplane` and
  `iwasawaCompatibleMeasureExistence` deduces `EisensteinImaginaryAxisHolomorphyStatement` from
  the norm bound. `eisensteinImaginaryContinuationBridge` with
  `eisensteinMeromorphicContinuation` and `eisensteinAbsoluteConvergence` then gives
  `EisensteinImaginaryContinuationStatement`.

Arthur 2005, Theorem 7.2(a), states that `E(φ, λ)` and `M(w, λ)` are analytic on the imaginary
axis. `EisensteinImaginaryContinuationStatement` concerns only `E(φ, λ)`. The chain above derives
it from the `L²` bound for wave packets, as Lapid 2011 does in Lemma 10 (bound (19)) and
Proposition 6 (pp. 329–330). Lapid's §2 (p. 312) explicitly does not assume this holomorphy
a priori. On the intertwining side, the chain uses `intertwiningImaginaryUnitarity` (unitarity of
`M(w, λ)` on the imaginary axis) and the finite expansions of
`intertwiningSquareIntegrableExpansion`, not the wave-packet inner product.
