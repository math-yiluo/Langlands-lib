# Bounded Laurent sequences and the punctured disc

Let $K$ be a field and $R=\prod_{i\in\mathbb N} K$. The map `laurentEvaluation`
sends a Laurent series over $R$ to its coordinate series over $K$.
`SequenceLaurentStatement` asserts that it embeds $R((t))$ into the ring of
sequences in $K((t))$ with image `CharacterAction.boundedSequences` for the
$t$-adic valuation ring. Thus one bound on the pole orders must work for all
coordinates, including when there are infinitely many distinct series.

For an affine scheme $V$ over $K[[t]]$ and a sequence of $K((t))$-points of
$V$ over this base, the statement also gives an equivalence. There is a unique
$R((t))$-point inducing the sequence exactly when the values of each global
function form a bounded sequence. Different functions may have different bounds.

This is an auxiliary criterion for bounding families of loop representatives
in the truncation argument of Ngô §3.4. It arises by applying the common pole
bound to the coordinate ring of an affine target.
