# Plancherel reduction at `GL_n(𝒪_F)`

`generalLinearSourcePlancherelReduction` proves
`GeneralLinearSourcePlancherelReductionStatement` (module
`GeneralLinearSourcePlancherel`). The theorem takes the continuity of
Proposition VI.3.1, the two assertions of Théorème VII.2.5, Théorème VIII.1.1
and formula VIII.1 (3) as hypotheses for connected reductive groups at a
special-vertex compact with the measures normalized by it. The proof
establishes the compact subgroup properties for `GL_n(𝒪_F)` and applies
these five hypotheses to the general linear group.

The theorem is in the namespace `Langlands.HarishChandraSchwartz`. On this
page `GeneralLinear.` names are relative to `Langlands.GroupScheme`;
`temperedInductionAt` and the names with the prefix `GlobalSynthesis.` are
relative to `Langlands.HarishChandraSchwartz.RationalSemistandard`;
`RationalDynamicSource.ambientHaar` is relative to `Langlands.Plancherel`;
`isConnectedReductive_generalLinear` is in `Langlands.GroupScheme`;
`SimultaneousStandardBasisAt` is in `Langlands.BruhatTits.SpecialCompact`;
`RationalPointFamily.FiniteCartanCovering` is relative to
`Langlands.Aubert.General`; all other unqualified names are in
`Langlands.HarishChandraSchwartz`.

## The proof

1. **The compact.** For the field `F`, the rank `n` and the cocharacter `ν`
   with strictly decreasing coordinates, `generalLinearPacketCompact` gives
   an open subgroup `L` of `GL_n(F)` whose underlying subgroup is the group
   of integral points of `GeneralLinear.standardIntegralModel`, together
   with its compactness, `WeakExpansion.IsSpecialVertexCompact ν hi L`, a
   simultaneous standard basis `SimultaneousStandardBasisAt i ν L` and a
   finite Cartan covering `RationalPointFamily.FiniteCartanCovering F i ν L`.
   Given an open subgroup `K` with the same underlying subgroup, `K = L` by
   injectivity of `OpenSubgroup.toSubgroup`. `generalLinearIntegralCompact`
   gives the special compact properties and the Iwasawa pair with the
   minimal parabolic for the subgroup of integral points. Rewriting along
   the equality of subgroups transports these properties to `K`. These
   four facts are the first part of the conclusion.
2. **The group data.** The proof names the connected reductive structure
   `isConnectedReductive_generalLinear F (Fin n)`, the instance
   `AlgebraicGeometry.LocallyOfFiniteType` from its smoothness field, the maximal split torus
   `GeneralLinear.isMaximalSplitTorus_diagonalTorus`, and the genericity of
   `ν` from `GeneralLinear.isGenericCocharacter_diagonalTorus_iff` and the
   injectivity of a strictly antitone function. These are proofs of
   propositions, equal by proof irrelevance to those in the statement.
3. **The `L²` weight.** `rationalXiSquareIntegrable_of_upperBound
   rationalXiUpperBound`, with `K` both as the compact carrying the basis
   and the covering of step 1 and as the compact of the Iwasawa pair, gives
   `SquareIntegrableWeight` for `RationalDynamicSource.ambientHaar K hK`,
   `rationalXi hK hPK` and the height of `ρ`.
4. **Tempered induction.** For every semistandard index and every inducing
   representation that is square-integrable modulo the split center,
   `temperedInductionAt` at `K`, from the special compact properties and the
   closedness of `ρ`, gives tempered coefficients of the normalized
   induction.
5. **Schwartz membership.** The continuity hypothesis at `GL_n`, `K` and
   the given data gives `GlobalSynthesis.ComponentContinuityStatement`, and
   `GlobalSynthesis.schwartzMembership_of_componentContinuity` turns it
   into the Schwartz membership `hsynth` of the weighted synthesis.
6. **The four assertions.** The isometry and the inverse hypotheses applied
   to `GL_n`, `K` and the data give the first two assertions. The
   surjectivity hypothesis applied to the same data with `hsynth`, the
   special compact properties and the equalities of compacts gives
   VIII.1.1, and `hsynth` is the witness of its existential. The character
   inversion hypothesis applied with the tempered induction of step 4 and
   the weight of step 3 gives VIII.1 (3), and these two proofs are the
   witnesses of its existential.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

The modules below are in `Langlands.HarmonicAnalysis.HarishChandraSchwartz`
unless a full name is given.

- `GeneralLinearPacketCompactProof`: `generalLinearPacketCompact`.
- `GeneralLinearIntegralCompactProof`: `generalLinearIntegralCompact`.
- `RationalXiSquareIntegrableOfUpperBound` and `RationalXiUpperBoundProof`:
  `rationalXiSquareIntegrable_of_upperBound` and `rationalXiUpperBound`.
- `RationalSemistandardTemperedInductionAtProof`: `temperedInductionAt`.
- `RationalSemistandardWeightedSynthesis`:
  `GlobalSynthesis.schwartzMembership_of_componentContinuity`.
- `Langlands.GroupScheme.Reductive.GeneralLinear` and
  `Langlands.GroupScheme.Rational.GeneralLinearGenericCentralizer`: the
  connected reductive structure of `GL_n` and the genericity criterion.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
registered as `waldspurger-2003-plancherel` (SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`).
The specialization uses I.1 (printed p. 240), Proposition VI.3.1 (printed
p. 302), Théorème VII.2.5 and VIII.1 (printed p. 320).
[DOI](https://doi.org/10.1017/S1474748003000082)
