# Bounded shortening and the Jacquet table

`starJacquetTable` proves `StarJacquetTableStatement`, the
[bounded table construction](StarJacquetTable.md), with the same universe
parameters `t v k i g r o a w u`. The module proves three auxiliary facts
first, in the namespace `StarTableData`.

## Degree of a shortened key

The private lemma `degree_sum` rewrites the standard degree of a key `x`
with `(B.P x).bad = 0`. The field `PacketTable.degree` gives the degree as
the catalog dimension of the blocks of `x`, and with no bad blocks this is
`∑ j, (B.P x).family.dim j`, the sum of the dimensions of the good blocks.

`degree_le` shows that for a `TableShortening` `C` of an occurrence `σ` at
`(ρ, d)`, `C.key.G.degree ≤ σ.key.G.degree`. Both keys have good parity
(`C.good`, `σ.good`), so both degrees are sums of good dimensions. The
embedding `C.row.f` sends each block `j` of the shortened key to a block of
the source key. By `C.row.after` and `C.row.before` the two dimensions are
`dim c * e'` and `dim c * e`, where `(c, e)` is the source label and `e'` is
its second coordinate after `shortenLabel (ρ, d)`. Thus `e' = e - 2` when
`(c, e) = (ρ, d)` and `e' = e` otherwise. Hence `e' ≤ e`, and termwise
`Q.dim j ≤ P.dim (C.row.f j)`. Summing gives the sum over the image of
`C.row.f` (`Finset.sum_map`). That sum is at most the sum over all source
blocks because the image is a subset of `Finset.univ` and the dimensions
are natural numbers.

## Pairing bijections in the bounded range

`pairings` shows that `StarTablePairings L G` implies
`StarTablePairings (StarBounded.cut G.degree L) G`. For an index `H` with
`H.degree ≤ G.degree` and a tempered parameter, the occurrences of the cut
table are the subtype of the original occurrences cut out by
`H.degree ≤ G.degree`, with the same pairing. Injectivity follows by
applying the original injectivity to the underlying occurrences
(`Subtype.ext`). Surjectivity attaches the degree bound to an original
preimage.

`pairingAt` restates a `StarTablePairings` hypothesis at a key
`x = ⟨H, rfl, φ⟩` of the table at `K`, given `x.G.degree ≤ G.degree` and
temperedness of `x`.

## The main proof

Introduce the three implications, the assignment `L`, the index `G`, the
tag `K` and the three hypotheses. `StarSpectralStatement` applied to
`L.TemperedInput G` and `StarSpectral.InRange (L.transfer K) G.degree`
gives injectivity of `TableOcc.code` on the cut table `B` and the
good-parity clause. `pairings` gives the first conjunct, and the
good-parity clause is the second.

For the third conjunct take labels `M` and `A : StarTableData B E M`. For
an occurrence `σ` and a present block `(ρ, d)` with `2 ≤ d`, `A.powers`
gives a `StarTablePower` `H`. The source occurrence lies in the cut table,
so its subtype proof gives `σ.key.G.degree ≤ G.degree`. Then `degree_le`
applied to `H.cut` gives the bound for the shortened key. Apply
`TableShortening.topOfSupported` to `H.cut` with:

- the injective code;
- the given operators `A.jac` and their property `A.actual`;
- `H.route` and the factorial divisibility `H.integral`;
- injectivity of the source pairing, from `pairingAt` at `σ.key`;
- bijectivity of the target pairing, from `pairingAt` at `H.cut.key`, which
  is tempered by `H.cut.tempered`;
- independence of characters at the target, the second component of
  `LocalIndependenceStatement`;
- the even orthogonal comparison `H.twist` and the supported identity
  `H.supported`.

This realizes the top derivative of `tableSpectrum B M code A.jac` at
`(σ, ρ, d)`.

The `JacquetTable` `T` is `⟨M, code, A.jac, top⟩`, so `T.L = M` and
`T.jac = A.jac` hold by `rfl`. The table therefore keeps the given labels
and operators. `JacquetTable.previous_of_restrict` gives `T.Previous` from
two inputs:

- the criterion `T.spectrum.system.Criterion`, from
  `JacquetCriterionStatement` applied to `T.spectrum`, with
  `TableOcc.gen_sq` (every generator value squares to one, in particular at
  lengths below two) and `T.top` for the top derivatives;
- the restriction data `A.restrictions code`, stated for
  `tableSpectrum B M code A.jac`, which is `T.spectrum`.
