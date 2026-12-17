# Realization of the arithmetic proper direct image

`Langlands.Geometry.Perverse.arithmeticWeights` proves
[`ArithmeticWeightsStatement`](ArithmeticWeights.md). Write $R_X$ for
`weilRealization k ℓ X`. The test for `ArithmeticPure` at weight $w$ is
`WeilPure` at the same weight and embedding on $R_X K$.

`realizationProperIso` uses the compactification $X\xrightarrow{1} X
\xrightarrow{f}Y$ for a proper morphism. The arithmetic comparison
`boundedConstructibleLowerShriekOfCompactificationOfIsProperIso` identifies
the associated compact direct image with the restriction of the derived
direct image to bounded constructible complexes. This restriction agrees
with `push` by definition and proof irrelevance. Follow the inverse
comparison by `weilRealizationLowerShriekIso` and the Weil comparison
`derivedLowerShriekIsoDerivedLowerStar` to obtain the natural isomorphism
of functors on the arithmetic bounded constructible category

$$
 R_Y \circ Rf_* \simeq R_Y \circ Rf_!^c
 \simeq Rf_!^{\mathrm{Weil}} \circ R_X
 \simeq Rf_*^{\mathrm{Weil}} \circ R_X,
$$

where $c$ denotes the displayed compactification.

`arithmeticWeights` uses the preservation of bounded constructibility given by
`boundedConstructible_rightDerivedLowerStar_obj` in
`BoundedConstructibleLowerStarDeligne`. Proper direct image preserves purity
of the realization by `WeilPure.proper`. Transport this result back across
the comparison at the given complex. The same proof of `PushStable` works
for the isomorphism and for every choice of $\iota$, $w$ and $K$.

For shifts, `weilRealizationShiftIso` identifies $R_X(K[n])$ with
$(R_X K)[n]$. By `WeilPure.of_iso` and `weilPure_shift_iff`, purity at
$w+n$ on the first object is equivalent to purity at $w$ on $R_X K$.
