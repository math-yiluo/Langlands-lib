# Principal rows and Haar data of the positive key changes from charts

The module `Langlands.Endoscopy.CoTempered.MixedKeyCharts` supplies the two inputs of
`MixedKeyRows.RowPair.keyChange` that do not come from the GL rows themselves: the
principal rows at the two keys with the change relation between them, and the
compatibility of the Haar measures of the two GL groups. It reads both from orbit
charts (`PrincipalCuts.OrbitChart` of the modules `Classification.AubertRow` and
`Classification.AubertOrbit`) and from one family of rational transfer equations, or
one normalized matching datum, shared by the two keys. All declarations have complete
proofs from results in the Library; the module states no open statement.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv 2410.13504 (cited as AGIKMS). In
§7.6 case (c) the comparison at the two positive keys uses one twisted endoscopic
transfer between the twisted group `GL_N(E) ⋊ θ` and one endoscopic group, with one
choice of transfer factors and measures; the two keys of the Library's packet tables
differ in how their GL groups and identity components are identified with these
groups. This module formalizes that situation: the matching relation at each key is
one fixed family of rows read in charts, and the charts at the two keys are related by
the change of GL coordinates of the row pair and by the identification `connectedMap`
of the identity components.

## Contents

Throughout, `D` is a family of transfers (`PacketTable.Transfers`) for a packet table
`B`, `a b` are two keys, `A` is a locally compact group with an automorphism `θ` (the
fixed twisted group) and `T` is a locally compact group (the fixed endoscopic group).
A chart `C : OrbitChart A (D.gl x).glGroup θ (D.gl x).twist` is a topological group
isomorphism `C.e` from `A` to the GL group of `x` carrying `θ` to the twist of `x` and
the Haar measure of `A` to that of the GL group; `J : OrbitChart T
(connected (B.group x)) 1 1` is the same for the identity component.
`D.chartRows x C J rows` is the family of rows `rows` pushed to the key `x` along
`C, J` (`PacketTable.Transfers.chartRows`).

- `chartRows_change C J C' J' rows e he hg hC hJ`: if `e` is a topological group
  isomorphism from the GL group of `a` to that of `b` intertwining the twists (`he`),
  with `e ∘ C.e = C'.e` (`hC`), and the identification `connectedMap hg` of the
  identity components (for `hg : (B.P a).group = (B.P b).group`) satisfies
  `connectedMap hg ∘ J.e = J'.e` (`hJ`), then every row of `D.chartRows b C' J' rows`
  is the change along `e` and `connectedMap hg` of a row of `D.chartRows a C J rows`
  (`Row.Change`). The proof takes for a pushed row `R.push C' J'` the row
  `R.push C J` and the change `Row.change`.
- `chart_haar C C' e hC`: if `e` from the GL group of `b` to that of `a` satisfies
  `e ∘ C'.e = C.e`, then `e` carries the Haar measure of the GL group of `b` to that
  of `a`. Both measures are images of the Haar measure of `A` (`OrbitChart.haar`),
  and `Measure.map_map` composes the images.
- `rowChange_haar src tgt μ hs ht`: for GL rows `src` at `a` and `tgt` at `b` (of
  representations of `GL_N(E)`, `MixedOperators.Row`), if one measure `μ` on
  `GL_N(E)`, with its Borel structure for the topology of `E`, is carried by
  `src.group` to the Haar measure at `a` and by `tgt.group` to the Haar measure at
  `b`, then the change of GL coordinates `rowChange src tgt = src.group ∘
  tgt.group⁻¹` carries the Haar measure at `b` to that at `a`.
- `RowPair.keyChangeOfCharts P hg rows C J C' J' hm hm' hC hJ`: the key change
  `MixedComparisonKeys.KeyChange D (fieldData F E) a b P.β` of a row pair `P`
  (`MixedKeyRows.RowPair`) when the principal matching at `a` holds exactly when
  every row of `rows` matches the tests pulled back along `C, J` (`hm`), the same
  holds at `b` along `C', J'` (`hm'`), the change of GL coordinates of the pair
  satisfies `rowChange P.srcRow P.tgtRow ∘ C'.e = C.e` (`hC`), and `connectedMap hg ∘
  J.e = J'.e` (`hJ`). The principal rows are `D.chartRows a C J rows` and
  `D.chartRows b C' J' rows`, presented by `Transfers.presents_chartRows`; the change
  relation is `chartRows_change` for the inverse of `rowChange P.srcRow P.tgtRow`
  (whose compatibility with the twists is `rowChange_symm_twist`), and the Haar
  compatibility is `chart_haar`. The sign of the key change is the sign `P.β` of the
  row pair.
- `RowPair.keyChangeOfMatchingData P hg M C J C' J' hm hm' hC hJ`: the same key
  change when the principal matching at both keys is given by one normalized matching
  datum `M : PrincipalCuts.Rational.MatchingData N Q S` in the charts
  (`Transfers.UsesMatchingData`, `hm` at `a` and `hm'` at `b`). It is
  `keyChangeOfCharts` for the rows `M.fixed`, with the matching conditions obtained
  from `MatchingData.matches_fixed` as in `Transfers.presents_fixed`.

## Use

The key change `Kc s` at each `s` in the comparison statements of
`MixedComparisonPair` can be taken as `(P s).keyChangeOfMatchingData hg M C J C' J'
hm hm' hC hJ` for the row pairs `P s` of `MixedKeyRows`, so that its sign is the sign
`(P s).β` that the factor inputs of the same row pairs carry. The remaining inputs are
the charts at the two keys, the hypothesis that one matching datum gives the
principal matching at both keys, and the two compatibilities `hC` and `hJ` of the
charts with the coordinate changes.
