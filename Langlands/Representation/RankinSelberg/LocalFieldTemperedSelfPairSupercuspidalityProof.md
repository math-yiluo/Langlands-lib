# Proof: supercuspidality of tempered representations from the self-pair L-factor

The module `Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof`,
namespace `Langlands.RankinSelberg`, proves the proposition
`LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV}` of the module
`Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements` as the theorem
`localFieldTemperedSelfPairSupercuspidality`. Let `K` be a nonarchimedean local field of
characteristic zero with residue cardinality `q`, and let `π` be an irreducible tempered
representation of `GL_n(K)`, `n > 0`, with `L(s, π × π̌) = 1 / P(q^{-s})`. If
`P.rootMultiplicity 1 ≤ 1` (`L(s, π × π̌)` has at most a simple pole at `s = 0`) and `P(q) ≠ 0`
(no pole at `s = −1`), then `π` is supercuspidal. The hypothesis does not assume that `1` is a
root of `P`; the proof shows that it is one.

The theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Amer. J. Math. 105
(1983): Proposition (8.1)(ii) (printed p. 443), Theorem (8.2) (printed pp. 443–445) and
Proposition (8.4) (printed pp. 451–452), with the description of irreducible tempered
representations as normalized parabolic inductions of irreducible square-integrable
representations. The derivation followed is the one in the Markdown of
`LocalFieldSelfPairPoleStatements`, section `LocalFieldTemperedSelfPairSupercuspidalityStatement`.
The Library proves the ingredients over a p-adic field `F : PadicField p` with its canonical
topology:

- `temperedSquareIntegrableBlockDecomposition` (module
  `Langlands.Representation.RankinSelberg.TemperedTwistSupercuspidalPoleClassification`), with
  the exhaustion `Classification.temperedBlockExhaustion` (module
  `Langlands.Representation.Classification.TemperedBlockExhaustionProof`): an irreducible
  tempered representation of `GL_(k+1)(F)` is equivalent to a normalized product
  `F.canonicalNormalizedProductInduced (succBlockShape m hm) σ` of irreducible,
  square-integrable and unitarizable `σ_i` of `GL_(m_i+1)(F)`;
- `temperedLFactor : TemperedLFactorStatement` (module
  `Langlands.Representation.RankinSelberg.TemperedLFactorProof`), JPSS (8.4), in the form
  `TemperedLFactorStatement.blockShape` (module
  `Langlands.Representation.RankinSelberg.GroupedLFactorReduction`) for arbitrary block shapes:
  the L-polynomial of two such products is the product `∏_i ∏_j D_ij` of the L-polynomials
  `D_ij` of the pairs of blocks;
- `T.normalizedProductSmoothDualEquiv` (module
  `Langlands.Representation.RankinSelberg.BlockShapeSmoothDualGamma`): the smooth contragredient
  of a normalized product of admissible blocks is the normalized product of their smooth
  contragredients;
- the centred-segment form of JPSS (8.2), `reciprocal_of_centeredSegment_mixedPair` (module
  `Langlands.Representation.RankinSelberg.CenteredSegmentFamilyLProduct`), with
  `segmentHeadLFactor_of_squareIntegrable squareIntegrableLFactor squareIntegrableLFactor` and
  `supercuspidalEqualRankLFactor`;
- `isSupercuspidal_of_squareIntegrable_selfPair_eval_ne_zero` (module
  `Langlands.Representation.RankinSelberg.DiscreteSelfPairSupercuspidality`): an irreducible
  square-integrable representation of positive rank whose self-pair L-polynomial does not vanish
  at `q` is supercuspidal (the step "`k = 1`" of the derivation).

## Contents

- `squareIntegrable_selfPair_isRoot_one F ψ ν hn π hi hsq hP`: for `F : PadicField p` with its
  canonical topology, a self-dual Haar measure `ν` of `ψ`, `n > 0`, and an irreducible
  square-integrable `π : SmoothRep ℂ (GeneralLinear n F.Carrier)` whose self-pair L-polynomial
  is `P` (`IsPadicRankLPolynomial F ψ ν.val π (smoothContragredient π) P`), `P.IsRoot 1`. The
  proof writes `π` as the square-integrable representation of a centred segment of length `ℓ`
  with supercuspidal base `ρ` (`positiveBase` of `squareIntegrableSegmentParameter`, module
  `Langlands.Representation.Classification.CenteredUnitarySegmentParametrization`). The proof
  works with values and Lean's totalized inverse on `ℂ`, for which `0⁻¹ = 0`. By
  `reciprocal_of_centeredSegment_mixedPair` at the real twist `0`, for every `z` the value
  `(P(q^{-z}))⁻¹` is the product over `k < ℓ` of the values `(D(z + ℓ − 1 − k))⁻¹`, where
  `D(z) = ∏_a (1 − a q^{-z})` is the denominator of the base Euler data of `ρ × ρ̌` and
  `ℓ − 1 − k` is the shift `Global.PoleComparison.blockShift`. The base pair is a pair of a
  representation with its own contragredient, so `1` lies among the parameters of its base Euler factor (the field
  `SupercuspidalPairEuler.one_mem_iff` of the certified Euler data
  `centeredSegmentBaseEulerFamily`, with `isRankContragredient_dual_of_equiv`), and `D(0) = 0`
  (`denominator_zero`). The factor with `k = ℓ − 1` has shift `0`, so at `z = 0` its denominator
  value is `D(0) = 0` and its totalized inverse is `0` (`inv_zero`). The product is then `0`, so
  `(P(1))⁻¹ = 0` (as `q^0 = 1`), and `P(1) = 0` by `inv_eq_zero`. In terms of meromorphic
  functions this says that the base factor `L(s, ρ × ρ̌)` has a pole at `s = 0`, and so does
  `L(s, π × π̌)`; the value identity above is not an identity of meromorphic functions at such a
  pole. The first lines of the proof are those of
  `isSupercuspidal_of_squareIntegrable_selfPair_eval_ne_zero`, which uses the shift `1` instead.
- `padicTemperedSelfPairSupercuspidal F π hi ht ψ ν hP hm hq`: the statement for a p-adic field
  `F : PadicField p` with its canonical topology, rank `k + 1`, an additive Haar measure `ν`,
  `ht : F.canonicalTopologicalData.IsTempered π`, and
  `hP : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient π) P`. The proof:
  1. `π` is admissible (`IsTempered.isAdmissible`); a self-dual Haar measure `ν₀` of `ψ` exists
     (`HighlyRamified.nonempty_selfDualHaar`).
  2. `temperedSquareIntegrableBlockDecomposition` gives `l` blocks `σ_i` and an equivalence `e`
     of `π` with the normalized product `i_B(σ)` of the block shape `B = succBlockShape m hm`.
  3. `TemperedLFactorStatement.blockShape` for `temperedLFactor`, applied to the blocks `σ_i`
     and their smooth contragredients `σ̌_j` (irreducible by
     `SmoothRep.isIrreducible_contragredient_iff`, square-integrable by
     `PadicField.TopologicalData.isSquareIntegrable_smoothContragredient`), gives the
     L-polynomial `Q = ∏_i ∏_j D_ij` of `i_B(σ) × i_B(σ̌)` for `ν₀`, with `D_ij` the
     L-polynomial of `σ_i × σ̌_j`.
  4. The contragredient of `e` composed with `normalizedProductSmoothDualEquiv` is an equivalence
     of `π̌` with `i_B(σ̌)`. The L relation is invariant under equivalences
     (`IsPadicSymmetricLPolynomial.congr_equiv`) and does not depend on the additive Haar
     measure (`IsPadicSymmetricLPolynomial.unique_of_measure`), so `P = Q`.
  5. Every `D_ij` has constant coefficient `1` (`IsPadicRankLPolynomial.coeff_zero`), so the
     multiplicity of `1` as a root of `P` is `∑_i ∑_j` of those of the `D_ij`
     (`lPolynomialPoleOrderAtZero_prod_prod`; `lPolynomialPoleOrderAtZero` is `rootMultiplicity 1`
     by definition). Each diagonal `D_ii` has `1` as a root (`squareIntegrable_selfPair_isRoot_one`),
     so `l ≤ P.rootMultiplicity 1 ≤ 1`. The block sizes add up to `k + 1 > 0`, so `l = 1` and
     `P = D_00`.
  6. `isSupercuspidal_of_squareIntegrable_selfPair_eval_ne_zero` applied to `σ_0` and
     `D_00(q) = P(q) ≠ 0` shows that `σ_0` is supercuspidal. For a single block,
     `T.singleBlockNormalizedProductEquiv` (module `Langlands.Representation.Induction.SingleBlock`)
     identifies `i_B(σ)` with `σ_0` along the reindexing of `GL_(m_0+1)` as `GL_(k+1)`; that
     reindexing preserves supercuspidality
     (`SupercuspidalLFactorCharacterization.isSupercuspidal_comp_reindex_iff`), and
     `GeneralLinear.isSupercuspidal_of_equiv` carries supercuspidality back to `π`.
- `topologicalDataTemperedSelfPairSupercuspidal` (private): the same conclusion for arbitrary
  topological data `T : F.TopologicalData`, rank `k + 1`, in the terms of the target statement:
  `BaseChange.IsTemperedRep`, `AllField.RankinSelberg.IsPadicRankLPolynomial`, and the residue
  cardinality of `LocalFieldData.ofInstances F.Carrier`, all at the instances of `T`. The
  topological data of a p-adic field are unique
  (`PadicField.TopologicalData.eq_canonicalTopologicalData`), so `T` is the canonical one. At the
  canonical instances the three notions unfold definitionally to
  `F.canonicalTopologicalData.IsTempered` (both use the Borel σ-algebra of the quotient of
  `GL_n` by its centre), `IsPadicSymmetricLPolynomial F` (at successor ranks) and
  `F.canonicalTopologicalData.residueCardinality`, and `padicTemperedSelfPairSupercuspidal`
  applies.
- `localFieldTemperedSelfPairSupercuspidality :
  LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV}`: write `n = k + 1`, and view `K`
  as the p-adic field `CharZeroLocalField.padicField K` over `ℚ_p`, `p` the residue
  characteristic, with the topological data `CharZeroLocalField.topologicalData K` (module
  `Langlands.LocalField.CharZeroPadicRealization`), which keep the carrier, field, topology and
  valuative relation of `K`; then apply `topologicalDataTemperedSelfPairSupercuspidal`.
