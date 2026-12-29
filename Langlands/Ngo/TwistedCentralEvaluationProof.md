# Evaluating a central section in a lattice chart

`Langlands.Ngo.twistedCentralEvaluation` proves
[`TwistedCentralEvaluationStatement`](TwistedCentralEvaluation.md). It computes
character values for a given section in any lattice chart for the chosen
outer frame and cameral lift.

## Comparison in the chart

Let $y$ be the section at $b\colon\operatorname{Spec} L\to H$, let $v$ be
its torus point via $d$, and let $z$ be its projection to the centralizer.
Apply `LatticeChart.char_eval` to $v$ on the identity test over
$\operatorname{Spec} L$. The base change equivalence projects $v$ to the
pullback of $y$ followed by $d$. Naturality of the torus coordinates
therefore applies, and the test projection acts by the identity on global
units. By `MatchesTorus`, the resulting coordinate at $n$ is the cameral
evaluation of $z$ in `Frame.ofLift s x` at $n$. Applying `Scheme.ΓSpecIso`
to the unit gives `chartValue C.char v n` in $L^\times$. This step works
for every $y$.

## Normalization at a central image

The auxiliary lemma `central_in_frame` handles an affine test identified
with $\operatorname{Spec} C$ over $k$. Full faithfulness of `algSpec`
expresses the split toral lift by an algebra map to $C$. Restriction to the
invariants gives the algebra structure used for the split centralizer.
`IsCameralEvaluation` supplies a split centralizer point and its evaluation
formula. Cancelling the affine identification shows that this point projects
to the specified central image of $t$.

Under the good characteristic hypothesis, `Cameral.IsComparison.center`
identifies the split comparison at a pinned character $m$ with the tensor
$1\otimes m(t)$. Evaluation at the lift sends this tensor to $m(t)$.
For a root of the twisted datum, pull its index back along `e.indexEquiv`.
Compatibility of `e.weightEquiv` with roots and `IsComparison.center_root`
give value one. For $C=L$, the assumed equality of structure maps gives an
affine identification with identity underlying map. The two transports
along `Scheme.ΓSpecIso` cancel, so the chart value at $e(m)$ is $m(t)$ and
all the root values are one.

This is the character calculation for the central map in Ngô,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), Proposition 3.9.7, p. 53. The proof of
Proposition 2.4.7 on p. 36 uses triviality of roots on the centre. The
calculation assumes the given cameral and torus comparisons. Finding a
central representative in each component is a separate step.
