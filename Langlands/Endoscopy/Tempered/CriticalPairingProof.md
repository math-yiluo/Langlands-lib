# Preparing the two selected sites

`criticalPairing` uses `Cover.mem` to read both site characters as the
distinguished character. These equalities supplement the two given
regroupings exactly as required by `Criteria.chosen`. Its test on the
complement is trivial.

In the unitary case `CriticalTrace.twistOfSwaps` applies `criticalSwap`
to each of the two datum actions. The centre inclusions and finiteness
of the trivial outer groups give the two simple twists by
`criticalSimple`. Triviality
of the outer groups also gives the first alternative of `InnerLifts`.
By `Cover.pair` every site in the cover is one of these two. Its simple
twist and trivial outer group witness `CriticalTrace.Half`. In the
other case the twists and inner lifts are given directly and the
conditional half-weight requirement is vacuous.

Use `Cover.covers` at the prescribed radius. The induction, companion
and place data are already expressed on the resulting expansion, so
they complete `Pair` without a change of prediction or an exchange of
the roles of the forms.
