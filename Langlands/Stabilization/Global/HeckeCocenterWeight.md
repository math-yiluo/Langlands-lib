# Auxiliary choices and the character of the cocenter

Arthur, *The endoscopic classification of representations*, §3.2, p. 134, asserts independence of the evaluated summand of (3.2.3) under change of auxiliary data. The character twist is motivated by Arthur, *The invariant trace formula II. Global theory*, Lemma 4.3, p. 518. `HeckeCocenterWeightStatement` gives an internal comparison through a common finer group, using the local operators of `Endoscopy.Global.AuxiliaryTwistTransport` and the ordinary residual comparison of `HeckeWeightedTransfer`.

## Recovering the weight from the local operators

For a continuous character \(\chi\) of a component's adelic group and an adelic point \(x\), write \(x_v\) for its projection and \(j_v\) for insertion at \(v\). If \(\chi(j_v x_v)=1\) outside \(V\), then
\[
  \prod_{v\in V}\chi(j_v x_v)=\chi(x).
\]
`truncated` evaluates the character on the truncation of \(x\) by induction on the finite set of places. On all supersets of \(V\) the product is constant. Truncations converge to \(x\), so `product_of_trivial_outside` follows from continuity and uniqueness of limits.

For a weighted pullback, `LocalWeight` identifies its local multipliers with restrictions of \(\chi\) to single places. `inserted` checks the identification of local component points with the coordinates used for truncation. By `GlobalKGroup.identification`, \(x\) is integral at almost every finite place. The finer levels agree with the integral subgroups away from the exceptional set, and the weighted operators have trivial multipliers there outside a further finite set. This proves `integral_weight`.

`scalar_product` separates a product on places into one factor for the joint infinite block and one factor for each finite block. For an arbitrary large enough block stage, `TransferData.stage_surjective` provides a set of places containing the finer exceptional set and giving that stage. It contains all infinite places and the finite places required by `integral_weight`. The preceding character identity then gives `factors_of_local` in the coordinates of the finer chart.

For a realization \(L\) of the ratio cocycle on the cocenter, the multiplier on functions is **the inverse** of `L.character`. Its restrictions are the local multipliers of `L.weighted`. The normalized torus pairing gives triviality on rational points by `L.automorphic`. `ofLocal` transports this property along the chart isomorphism and uses the proved product formula. `cocenter` uses the unitary hypothesis for `L.character` to obtain a `Weight`. In `pull_value` the identification of the normalized map on adelic tensors with `L.pull` uses the formula for `evaluate` and composition of the adelic point maps.

## Two choices above the same source test

Fix a realized datum, original central character, source levels, normalized torus pairing and common finer auxiliary presentation. Each `HeckeAuxiliaryRead.Choice` gives a second auxiliary presentation, an attached homomorphism from the finer group, a cocenter realization with unitary character, the compatible central map, analytic data for the local operators, transfer data with their hypotheses, the normalized orbital comparison and a chart. There is also a chart and transfer hypotheses on the common group. The chart assumptions concern surjective tensor evaluation, products on sufficiently large stages and the reading of equivalent stable orbital data.

A source test may start at any exceptional set. `Matches` means adelic transfer after reindexing that test to the chosen presentation. Each choice has a match. The source identifications act by change of exceptional set with unchanged reference vectors. `reindex_trans` and `Choice.source` show that passing through either choice gives the same source on the common group. `Lifted` states that the transported target matches this source and its finer Hecke function is the cocenter pullback, point by point.

Assume ordinary diagram inputs at all three sites, quasisplitness at the common site and `HeckeDiagram.Change` at the given nonnegative radius along both homomorphisms. The latter compares the ordinary operators, occurrences, proper classes, coefficients and descendant rows recursively for the constructed twists. `Choice.stable` compares a chosen transfer to any common transfer using `HeckeAuxiliaryRead.residual`. `Choice.common` uses the lift of the first transfer as the common representative in both comparisons. This proves equality of the two original residuals for all matching representatives. Existence of a common presentation and the stated comparison data is assumed.
