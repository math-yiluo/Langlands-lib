# Pointwise vanishing and idempotence of Arthur's truncation

`Langlands.Global.ArthurTruncation.truncationProjection` proves
[`TruncationProjectionStatement`](ArthurTruncationStatement.md), Arthur 2005, Proposition
13.1(a),(b). The data are a connected reductive group `G` over a number field `F`, a maximal
split torus `i : T → G` and a generic cocharacter `ν`. For these data the theorem produces a
subgroup `K` of `G(𝔸_F)` with the following properties:

- `K` is a compact Iwasawa subgroup for the minimal standard parabolic `P_0`, so
  `P_0(𝔸) K = G(𝔸)`;
- `K` is maximal compact (`IsMaximalCompactSubgroup`);
- `K` is compatible with the positive torus of every actual algebraic Siegel setup for `T`, `i`
  and `ν` (`AdelicSiegelFactors.IsPositiveTorusCompatible`);
- `K` satisfies `IsTruncationIdempotent` for every reflection datum `D` and every witness `hρ`
  that real character restriction for `P_0` is bijective.

`IsTruncationIdempotent` gives a constant `C`. For every truncation parameter `T` with
`β(T) > C` for all simple relative roots `β` and every measurable, locally bounded, left
`G(F)`-invariant `φ`, it asserts two things. The constant term of `Λ^T φ` along a standard
parabolic vanishes at `x` when a testing weight is positive at `H_0(x) − T`; this is (a). And
`Λ^T (Λ^T φ) = Λ^T φ` pointwise; this is (b).

## Implemented proof

The proof is a projection of
[`ArthurSiegelSetsStatement`](ArthurSiegelSetsStatement.md), which the theorem
`Langlands.Global.ArthurTruncation.arthurSiegelSets` proves in
[ArthurSiegelSetsProof](ArthurSiegelSetsProof.md). For the same data,
`ArthurSiegelSetsStatement` gives a subgroup `K` with the same Iwasawa witness `hK`, the same
maximality and the same positive-torus compatibility. For every `D` and `hρ` it gives a
conjunction of five properties: Siegel covering, `IsTruncationIdempotent hG hi D hK hρ`, the
ambient and relative Siegel partitions, and restricted rapid decay. The proof keeps `K`, `hK`,
the maximality and the compatibility. For each `D` and `hρ` it keeps the second conjunct and
discards the other four.

The mathematical content is in the inputs of `arthurSiegelSets`. Its witness `K` is built by
`exists_compatible_parabolicIwasawaCompact` from Iwasawa decompositions at the finite and
infinite places. Its idempotence conjunct is `iwasawaTruncationIdempotent`, which proves
vanishing and idempotence for every compact Iwasawa subgroup; see
[ArthurTruncationIdempotenceProof](ArthurTruncationIdempotenceProof.md). The single `K`
required by `TruncationProjectionStatement`, also maximal compact and positive-torus
compatible, is the witness of `arthurSiegelSets`.

## Sources

- J. Arthur, *An introduction to the trace formula* (2005), in
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: §4, p. 24, for the choice of a
  suitable maximal compact subgroup `K` with `G(𝔸) = P_0(𝔸) K`; §13, Proposition 13.1(a),(b),
  pp. 68–69.
- J. Arthur, *A trace formula for reductive groups II* (1980), registered as
  `arthur-1980-trace-formula-reductive-groups-II`, §1, Lemma 1.1 and Corollary 1.2,
  pp. 89–91, for the cancellation argument that the idempotence input follows.
