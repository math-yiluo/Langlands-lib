# The two Speh recurrences

Let `Γ` be a segment with center `c` and special head `γ`. Write `u_k(Γ)` for a Langlands
head of the centered multisegment `spehSegmentMultisegment Γ k`, the multisegment of
`ν^((k-1)/2) Γ, …, ν^(-(k-1)/2) Γ`. The module proves the recurrences

- `exists_topStep`: `ν^(k/2) γ × u_k(ν^(-1/2) Γ) ↠ u_(k+1)(Γ)`;
- `exists_bottomStep`: `u_k(ν^(1/2) Γ) × ν^(-k/2) γ ↠ u_(k+1)(Γ)`.

The multisegment identities behind them are `spehSegmentMultisegment_succ'` and
`spehSegmentMultisegment_succ_top`. The general step is `exists_prod_surjective_of_pairDatum`:
if `E` and `D` are data of segment heads, no segment of `E` precedes one of `D`, and
`E.induced ↠ A`, `D.induced ↠ B` with `A`, `B` irreducible, then `A × B` maps onto every
Langlands head of `E.multisegment + D.multisegment`. Its proof concatenates the data
(`pairDatumInducedIso`), takes an irreducible quotient of `A × B`, and uses the uniqueness
of the Langlands head of a standard module (`orderedSegmentHeadProductIndependence` and the
head relation of `SegmentSocleDecreasingHead`).

`HasCenter.of_mem_spehSegmentMultisegment` records the centers `c + (k-1)/2 - i` of the
segments of the centered multisegment. The recurrences are the ones of Tadić (1986) for
`u(δ, k)` used in Mœglin–Waldspurger (1989), §I.5.
