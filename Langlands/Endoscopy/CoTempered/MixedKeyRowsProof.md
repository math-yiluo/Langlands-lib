# Hatted families have the same total character

The module `Langlands.Endoscopy.CoTempered.MixedKeyRowsProof` proves
`HattedTraceStatement` of the module `MixedKeyRows`:

`theorem hattedTrace : HattedTraceStatement.{u,t,v,k,i,g,r,o,w}`.

Two hatted families `Y`, `Y'` (`MixedMarkedSplit.Hatted`) for the same case data have
the same total character: the sums of the traces of their members agree at every point
of `W_E × SL₂ × SL₂`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS). The
statement is the fact behind the use, in §7.6 case (c), of the sign `β(ψ)` of
Proposition 4.5.2 and Corollary 4.5.3 for any decomposition of the same A-parameter:
every hatted family is a decomposition of one A-parameter, the sum of the blocks
`ρ_w ⊠ S_a ⊠ S_b` over the ambient labels of the replacement.

## Proof

The auxiliary results are in the namespace `HattedTrace`.

- `trace_eq_of_constituents`: two matrix representations `τ`, `τ'` of a topological
  group with the same nonzero Jordan–Hölder multiset `matrixConstituents` have the same
  character. A nonzero multiset forces both matrix objects to be continuous (otherwise
  `matrixConstituents` is `0`). Equal multisets `weilConstituents` give equal
  coefficient vectors `coefficients` (`weilConstituents_count`), and the character is
  the trace of the realized coefficients (`weilExactTrace_coefficients`); the
  character of the matrix object is the matrix trace (`Matrix.trace_toLin'_eq`).
- `sum_eq_of_labels`: let `val : Fin m → ℂ` and `val' : Fin m' → ℂ` carry labels
  `l`, `l'` with the same multiset of labels, and assume `val j = val' j'` whenever
  `l j = l' j'`. Then `∑ val = ∑ val'`. The proof writes both sums as the sum of one
  function `gl` of the labels over the common multiset; `gl a` is `val'` at a chosen
  index with label `a`.
- `wdWeil_of_trivial`: for an L-representation `τ` trivial on `SL₂`, its Weil part
  `wdWeil ν τ` at `w` is `τ (w, 1)`.
- `Labelled ν β M l`: the condition that `MixedMarkedSplit.Hatted` imposes on the
  member `M` with label `l = (w, a, b)`: `M` is simultaneously conjugate (`SimConj`) to
  `arthurBlock τ a b` for an L-representation `τ` trivial on `SL₂` whose Weil part has
  the single constituent `β w`.
- `Labelled.trace_eq`: two members with the same label have the same trace at every
  point `((x, d), e)`. Both traces are traces of `arthurBlock` (`SimConj.trace_eq`),
  that is, `tr τ(x, 1) · tr S_a(d) · tr S_b(e)` (`trace_arthurBlock` of the module
  `MixedScalarCoordinates`), and the two Weil traces agree by
  `trace_eq_of_constituents` and `wdWeil_of_trivial`.

`hattedTrace` takes the labels `z`, `z'` of the two hatted families, whose multisets
both equal the ambient multiset `(MixedShift.replacement X C dual hρ hg).ambient`, and
applies `sum_eq_of_labels` with `Labelled.trace_eq` at each point. Each member of a
hatted family satisfies `Labelled` with `ν = artinNorm X.D.factors.F X.D.factors.E`
and `β = R.basis`, which is exactly the last clause of `MixedMarkedSplit.Hatted`; the
diagonal decomposition and the positivity of the block dimensions in `Hatted` are not
used.
