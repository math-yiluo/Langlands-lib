# Ambient points in a stabilizer frame

Let $T$ be a scheme over $S$ and $H$ a group scheme over $S$.
`TwistedGroup.overSection` sends a section of $H_T$ to a map $T\to H$
over $S$. It applies `baseChangePointsEquiv` to the identity test over $T$
and identifies the resulting source with $T$. The lemma `overSection_left`
computes the underlying map as the section followed by the first projection
$H_T\to H$.

Fix a frame $s$ on $T$ for a twist $B$ of a group scheme. Applying
`chartIso` to a section before taking its ambient point has the same effect
as applying the chart at $s$ to that point. Indeed, `chartIso_apply` uses
the frame restricted to the identity test. Pulling back along the source
identification recovers $s$, so naturality of the chart gives the equality.
When the untwisted group is itself a pullback of $G$ from a field, the
inverse comparison between single and successive pullbacks preserves the
projection to $G$. This turns the chart identity into the identity for
`splitGroupFrame`.

`TwistedGroup.centralizer_overSection` applies this calculation to the
stabilizer of a split Lie point $x$. The construction of
[`centralizerIso`](CentralizerFrameIso.md) identifies the ranges of the two
stabilizer inclusions in the same ambient group. The equation
`IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp` therefore identifies the
inclusions after composing the twisted inclusion with the inverse chart.
Composing with the forward chart and evaluating on a section gives the
claimed compatibility with `splitGroupFrame`.
