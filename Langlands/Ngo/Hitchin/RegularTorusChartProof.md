# Restricting a mark and evaluating a transition in a torus chart

`Langlands.Ngo.Hitchin.regularTorusChart` proves
[`RegularTorusChartStatement`](RegularTorusChart.md). In the proof of
Proposition 5.5.1 of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(p. 98), the two lifts at infinity identify the centralizer there with a
fixed torus. The theorem assumes a natural chart on framed regular tests
and proves compatibility of evaluation with change of parameters.

## The graph of the mark

Write $F_A=A\times_B X$ and $p_A\colon F_A\to A$ for the first projection.
The mark $z_x=(\mathrm{id}_A,x)$ is a section of $p_A$ by `mark_projection`.
Since $X\to B$ is separated, so is its base change $p_A$. Thus
`IsClosedImmersion.of_comp` applied to $p_A\circ z_x=\mathrm{id}_A$ gives
that $z_x$ is a closed immersion.

For any $b\colon A'\to A$ over $B$, let $f\colon F_{A'}\to F_A$ be the
induced map. The lemma `mark_isPullback` considers the diagram

$$
\begin{array}{ccc}
 A' & \xrightarrow{b} & A \\
 \downarrow z_{x\circ b} && \downarrow z_x \\
 F_{A'} & \xrightarrow{f} & F_A \\
 \downarrow p_{A'} && \downarrow p_A \\
 A' & \xrightarrow{b} & A .
\end{array}
$$

The two paths around the upper square agree after projection to $A$ and
to $X$, so they agree as maps to $F_A$. The lower square is cartesian by
`family_isPullback`. The outer rectangle has identity vertical arrows by
the section equations. Hence `IsPullback.of_bot` makes the upper square
cartesian. Taking $b$ to be `testProjection A R` gives the required square.

## The transition over the coefficient scheme

Let $a\colon F_A\to C$ be the parameter, $L'=L\times_{F_A}F_{A'}$, and
$q\colon L'\to L$ the first projection. Over $C$ this projection is
`testPieceMap`. Write $\bar g\colon L\to J$ for the image of the section
$g\colon L\to a^*J$ under `baseChangePointsEquiv`.

`testTransition` combines the pullback of $g$ with the comparison
$f^*(a^*J)\simeq(a\circ f)^*J$. The lemma `testTransition_point` proves
that the resulting section corresponds to $\bar g\circ q$ over $C$.
Indeed, `Descent.pullbackComparison_hom_fst` identifies the projection
through the comparison to $J$ with the two successive projections.
The first projection of the pullback lift of $g$ is $g\circ q$ by
`pullback.lift_fst_assoc`. Projecting once more gives the claimed equality.

Evaluate this equality in the frame restricted along $q$ at a character
$\chi$. By `RegularTorusChart.natural` the value on $\bar g\circ q$ is the
image of the original value under the map on units induced by
$q^*\colon\Gamma(L,\mathcal O_L)\to\Gamma(L',\mathcal O_{L'})$.
This is the desired identity since `RegularTorusChart.chart` first applies
`baseChangePointsEquiv` and then evaluates in the frame.
