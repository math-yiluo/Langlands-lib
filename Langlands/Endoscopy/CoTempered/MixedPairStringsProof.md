# Centered strings from the decomposition of A-parameters

This module proves `MixedPairStringsStatement` (module `MixedPairStrings`) using
`arthurDecomposition` from `Langlands.Endoscopy.Parameter.ArthurDecompositionProof`.
That theorem expresses each A-parameter up to conjugacy as a block-diagonal sum of
blocks `φ ⊠ S_b`, where `φ` is an irreducible L-parameter of positive rank with bounded
image of the Weil group (AGIKMS, §1.5). The main result is

```
theorem mixedPairStrings : MixedPairStringsStatement.{u, t, l}
```

in `Langlands.Endoscopy.CoTempered.MixedOperators`. The argument follows the construction
of the Levi standard module in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv 2410.13504,
§3.3, pp. 67–68. Let `φ ⊠ S_b` be a summand of an A-parameter, with `φ` an irreducible
L-parameter of the Weil–Deligne group whose Weil image is bounded. Then `φ` is the
L-parameter of a discrete series `δ`, whose segment `Δ` has center `0`. The copies of `δ`
sit at the real exponents `(b-1)/2 - k` for `0 ≤ k < b`, and the product of these copies
has the Speh representation `u(δ, b)` as its quotient. The proof has two parts.

1. On the Galois side, the Langlands label of each row is a sum of Speh multisegments
   `u(Δ, b)` of segments `Δ` with center `0`.
2. On the representation side, rows with such labels are unitary row quotients of strings
   of discrete series.

## Traces of a block `φ ⊠ S_b`

The associated L-parameter of an A-parameter `Y` evaluates `Y` at
`t = ((w, x), diag(|w|^(1/2), |w|^(-1/2)))`. On a block `temperedArthurBlock φ b`, the
Arthur `SL₂` factor at this diagonal element is diagonal with entries
`(|w|^(1/2))^(b-1-2k)` (`ArthurBlocks.arthurEntry_diagonal`).

- `half_zpow_eq_artinPower` rewrites `(|w|^(1/2))^(b-1-2k)` as the real power
  `|w|^((b-1)/2 - k)` (`artinPower`).
- `trace_temperedArthurBlock` uses this to show that the trace of the block at `t` is
  `∑_{k<b} tr (φ |·|^((b-1)/2-k))(w, x)`, where the twist is `twistL (artinPower …)` and
  its trace is given by `trace_twistL_artinPower`.
- `trace_associated_of_blocks` concerns an A-parameter `Y` with `g Y(t) = (σ-reindexed
  block sum) g` for all `t`. Conjugating by `g` (`Matrix.trace_units_conj`), reindexing
  (`Equiv.sum_comp`) and taking block-diagonal traces (`Matrix.trace_blockDiagonal'`)
  show that the trace of the associated L-parameter at `(w, x)` is the double sum over
  blocks `i` and `k < b i` of the traces of `φ i |·|^((b i-1)/2-k)`.

## Labels on the Galois side

`artinLabel c₀ φ` is the multisegment that the supercuspidal correspondence `c₀` assigns
to an L-parameter `φ` (module `MixedArtinLabel`).

- For `exists_centered_label`, let `φ` be tempered of positive rank, with no invariant
  subspaces other than `0` and the whole space. Then `artinLabel c₀ φ` is one segment
  `Δ` with `HasCenter Δ 0`. Take a decomposition of `φ` into Artin blocks
  (`BlockDecomposition.exists_decomposition`). Irreducibility leaves a single block
  (`BlockDecomposition.single`), whose label is its segment (`ArtinBlock.label`). The
  traces agree (`artinLabel_congr`). The center is `0` by `ArtinBlock.center`, applied
  with the norm condition `BlockDecomposition.det_norm` that temperedness gives.
- `sum_singleton_twist_eq_speh` identifies `∑_{k<b} {Δ}.twist ((b-1)/2 - k)` with
  `spehSegmentMultisegment Δ b`.
- `multisegment_degree_sum` gives additivity of the degree over a sum
  indexed by a finite type.

`HasParameter.decomposedHead` treats one row. Let `π` correspond under a full
correspondence `c` to the family `Y` of A-parameters (`HasParameter c Y π h`), and assume
`ArthurDecompositionStatement`. Then there are finitely many segments `Δ i` with center
`0` and string lengths `b i > 0` such that `∑ i, b i * (Δ i).degree = ∑ j, d j` and
`∑ i, spehSegmentMultisegment (Δ i) (b i)` is a Langlands label of `π`.

- The proof realizes `c` as an assembly of a supercuspidal correspondence `c₀`
  (`assemblyOfFull`).
- It decomposes every `Y j` and indexes all blocks by `x : Σ j, Fin (r j)`. Each
  block has an irreducible tempered factor whose label is one centered segment `Δ x`
  (`exists_centered_label`).
- Let `φ₀` be an L-parameter whose trace is the sum of the traces of the associated
  parameters of the `Y j`. The trace formula above writes this trace as a sum over the
  twists `φ x |·|^((b x-1)/2-k)`, which all have positive rank. Additivity
  (`artinLabel_sum_fintype`), the twist rule (`artinLabel_twist`) and
  `sum_singleton_twist_eq_speh` give
  `artinLabel c₀ φ₀ = ∑ x, spehSegmentMultisegment (Δ x) (b x)`.
- An L-parameter `φ` of the local Weil group of `E` is moved to the Weil subgroup by
  `changeWeil` along the inverse of `standaloneWeilEquiv`. Moving it back returns `φ`.
  So `artinLabel_spec` gives the block label of the geometric parameter of `φ` that
  `HasParameter.head` asks for. This yields the Langlands label of `π`, and
  `BlockLabel.degree` gives the degree. The index type is listed as `Fin k` at the end
  (`Fintype.equivFin`).

## Rows on the representation side

`rowQuotients_of_centeredHeads` is stated for a `p`-adic field `K`, a block shape `B`
and a family `π` of representations of the blocks. Suppose every row `i` has finitely
many segments `Δ j` with center `0` and string lengths `b j > 0` that fill the row
(`∑ j, b j * (Δ j).degree = B.size i`), and that `∑ j, spehSegmentMultisegment (Δ j) (b j)`
is a Langlands label of `π i`. Then there are strings `A : Strings B` and discrete series
`τ` with `A.DiscreteSeries K τ` and
`UnitaryRowQuotients K B A.rows (A.weightBlocks K τ) A.rowWeights π`.

- The proof writes each segment as `tadicCenteredSegment ρ n hn 0` with `ρ` unitary
  (`SpehPair.exists_unitary_of_hasCenter`, `Segment.twist_zero`).
- It sets `count` to the number of segments, `degree` to the string lengths `b j`,
  and `dimension` to the segment degrees.
- It takes `τ` to be the chosen segment heads `tadicSegmentHead ρ hn`. Then
  `A.spehDatum K τ i j` is `tadicSpehDatum ρ hn (b j) _`, which is a discrete series by
  `tadicSpehDatum_isDiscreteSeries`.
- `TwistedGL.unitaryStringRows` gives a Speh family `J` such that the row products
  `A.rowProducts K J` are unitary row quotients.
- The label of the `i`-th row product is `∑ j, spehSegmentMultisegment (Δ j) (b j)`.
  Each factor has the label of its Speh representation
  (`SpehDatum.IsSpeh.isLanglandsHead`, using `isSegmentHead_tadicSegmentHead`). The
  product is irreducible (`bernsteinUnitaryProductIrreducibility`, with
  `spehUnitarizability`), so it has the sum of the labels
  (`irreducibleLanglandsHeadProduct`). This is the argument of the row quotients in
  `UnitaryStringRowsProof`.
- `π i` and the row product have the same label, so they are isomorphic
  (`multisegmentHeadClassification`). The quotient map and unitarizability transfer
  along the isomorphism (`IsIrreducibleQuotient.of_targetEquiv`,
  `isUnitarizable_iff_of_equiv`).

## The two rows

`pairRows_centeredHeads` checks the hypothesis of `rowQuotients_of_centeredHeads` for the
ordered two-block shape `BlockShape.ofPair a b` and the family `pairBlocks … P Q`. It
does so by cases on the row. Row `0` is `P` with the family `Y₁`, and row `1` is `Q` with
the family `Y₂`. Each case is `HasParameter.decomposedHead`.
`mixedPairStrings_of_decomposition` applies `rowQuotients_of_centeredHeads` with
`K = E.asPadicField` to the given additive character and self-dual Haar measure.

Finally, `mixedPairStrings` supplies `arthurDecomposition` to
`mixedPairStrings_of_decomposition`, discharging the decomposition hypothesis for
both families.
