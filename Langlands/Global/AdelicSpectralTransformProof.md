# The unitary spectral transform

`Langlands.Global.spectralTransform` proves `Langlands.Global.SpectralTransformStatement`
(module `Langlands.Global.AdelicSpectralTransformStatement`).

## Statement

`SpectralTransformStatement` is Arthur 2005, Theorem 7.2 (b), in the form of Getz–Hahn
(10.22)–(10.24): the operators `M(w, λ)` exist on the imaginary axis as operators between the
Hilbert spaces `H_P`, and for every such choice the map
`(F_P)_P ↦ ∑_P n_P⁻¹ ∫ E(F_P(λ), λ) dλ` on smooth compactly supported families extends to a
linear isometry from Arthur's space `L̂` into `L²(G(F) \ G(𝔸))` whose range is closed and
invariant under right translation by `G(𝔸)`. The statement's own Markdown records the
correspondence with the sources.

## Proof

The proof is one term. `Langlands.Global.spectralTransformReduction`
(module `Langlands.Global.AdelicSpectralTransformReduction`) derives the target from the five
propositions of `Langlands.Global.AdelicSpectralTransformInputs`. They are supplied as follows.

1. `ImaginaryIntertwiningExistenceStatement` (the operators `M(w, λ) : H_P → H_{P'}` at
   imaginary `λ`): `imaginaryIntertwiningExistenceBridge` applied to
   `intertwiningImaginaryUnitarity` (holomorphy and unitarity of `M(w, λ)` on the imaginary
   axis; Mœglin–Waldspurger IV.3.12, Lapid 2011 p.312) and `inducedRestrictionMemLp` (square
   integrability of the restrictions of elements of `A^2_P`).
2. `SymmetricFamilyDensityStatement` (density of the smooth compactly supported families in
   `L̂`; Delorme 2023, Lemma 6.2): `symmetricFamilyDensityBridge` applied to
   `intertwiningImaginaryUnitarity`, `intertwiningCocycle` in universe `0` (Bernstein–Lapid
   2024, Theorem 2.3 (5)), `intertwiningSquareIntegrableExpansion` (finite expansions of
   `M(w, λ) φ` in square-integrable forms; Lapid 2011, §2), `inducedRestrictionMemLp` and
   `intertwiningRepresentativeIndependence`.
3. `EisensteinImaginaryContinuationStatement` (continuations of Eisenstein series holomorphic
   near the imaginary axis): `eisensteinImaginaryContinuationBridge` applied to
   `eisensteinMeromorphicContinuation` in universe `0` (Bernstein–Lapid 2024, Theorem 2.3),
   Lapid's Proposition 6 (`EisensteinImaginaryAxisHolomorphyStatement`, obtained below) and
   `eisensteinAbsoluteConvergence` in universe `0`.
4. `SymmetricFamilyGramStatement` (the Gram identity for wave packets of smooth compactly
   supported families of `L̂`; Lapid 2011, Theorem 2): `symmetricFamilyGramBridge` applied to
   Lapid's Proposition 2 (`WavePacketInnerProductStatement`, obtained below),
   `intertwiningSquareIntegrableExpansion` and `inducedRestrictionMemLp`.
5. `WavePacketTranslationStatement` (right translates of wave packets of smooth compactly
   supported families lie in the closure of the wave packets): the theorem
   `wavePacketTranslation` (module `Langlands.Global.AdelicWavePacketTranslationProof`).

Lapid's Propositions 2 and 6 both come from Lapid's Proposition 2 for smooth wave packets under
local regularity, the theorem `localWavePacketInnerProduct`
(`LocalWavePacketInnerProductStatement`, module `Langlands.Global.AdelicLocalWavePacketProof`):

- Proposition 2 (`WavePacketInnerProductStatement`), whose continuations are holomorphic on all
  of `i𝔞_P^*`, is `wavePacketInnerProduct_of_local localWavePacketInnerProduct`
  (module `Langlands.Global.AdelicLocalWavePacketStatement`).
- Proposition 6 is the private theorem `spectralTransform_imaginaryAxisHolomorphy`, following
  Lapid 2011, §8 (pp.328–330). `localWavePacketNormBoundReduction` turns
  `localWavePacketInnerProduct`, together with `intertwiningSquareIntegrableExpansion`,
  `intertwiningImaginaryUnitarity` and `inducedInnerProductGram`, into the norm bound (19) of
  Lapid's Lemma 10 for smooth wave packets under local regularity;
  `boundedWavePacketNormBound_of_local` extends it, with `inducedInnerProductSesquilinear`, to
  bounded measurable coefficients; and `eisensteinImaginaryAxisHolomorphyReduction` derives
  Proposition 6 from that bound, the jointly continuous root-hyperplane form of the
  continuation of Eisenstein series (`eisensteinJointRootHyperplane`) and the existence of an
  Iwasawa-compatible Haar measure (`iwasawaCompatibleMeasureExistence`).

The Hilbert space argument that assembles the isometry, the closedness of its range and the
invariance of the range from the five inputs is in
`Langlands.Global.AdelicSpectralTransformReduction`; its Markdown describes it.

## Sources

- J. Arthur, *An introduction to the trace formula* (2005), §7, Theorem 7.2.
- J. Getz and H. Hahn, *An introduction to automorphic representations* (2024), §10.5,
  (10.22)–(10.24).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
  (2011), §§2–3, 8: Propositions 2 and 6, Lemma 10, Theorem 2.
- P. Delorme, the spectral theorem of Langlands (2023), Theorem 6.1 and Lemma 6.2.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series* (2024),
  Theorem 2.3.
