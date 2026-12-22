# Unit weights on independently averaged product tests: the proof

`Langlands.Endoscopy.Tempered.projectedProduct` proves
`Langlands.Endoscopy.Tempered.ProjectedProductStatement`. The statement, its
notation and its source (AGIKMS, Remark D.2.2) are on the page
`ProjectedProductStatement.md`. As there, $X,Y$ are the classical packets of the
two factors in the order of `P.pair.split`, $V,N$ their table charts at the base
Whittaker data, $s'$ is `projectPair V.c N.c s`, $\beta$ is
`factorChart P.positiveGroup P.negativeGroup V.β N.β` and $\sigma$ is the
distribution `(A.characters X Y).weighted (X.μ.prod Y.μ) (fun _ => 1)`, the sum
with weight one of the characters of the external products $X_j\boxtimes Y_k$
for product Haar measure.

The argument uses the following results of the Library:

* `Generic.split_blocks`, `Generic.factor_tempered` and
  `Generic.TemperedBlocks.sArthur_eq_zero` (module `Generic.DescentProof`) for the
  vanishing of the Arthur elements;
* `Generic.tableCoordinates` (module `Generic.TableCoordinatesProof`) for the
  connected coordinates of a table chart;
* `Generic.connectedDistribution` (module `Generic.ConnectedDistribution`) for the
  normalized packet sum on connected tests;
* `Generic.externalTrace` (module `Generic.ExternalTraceProof`) for characters of
  external tensor products on a finite tensor expansion;
* `packetAtZero_apply` and `TablePlace.productForm` (module `OrderedTests`).

No result on stabilization, on the local intertwining relation, on the
co-tempered case or on the value of the generic scalar enters the proof.

## Vanishing of both Arthur elements

The second clause of `P.B.Presents P.x` identifies temperedness of `P.x.ψ` with
`TemperedBlocks (P.B.P P.x)`: every block has Arthur dimension one. The fields
`twist_dim` and `twist_arthur` of the packet table give `TwistDimensions P.B.C`,
so twisting by the characters of a split preserves standard and Arthur
dimensions. By `split_blocks` at the component `P.p.component P.z`, the plus and
minus multisets add up to the blocks of the parameter, so each lies below it.
`factor_tempered` then shows that both twisted factors
`P.pair.split.pos.param` and `P.pair.split.neg.param` have tempered blocks, and
`TemperedBlocks.sArthur_eq_zero` gives `sArthur = 0` for each. No hypothesis
that the component is nonzero in the quotient enters, so this also covers the
identity component sign.

## One factor (`projected_factor`)

Let $X$ be a classical packet at a parameter of the table with chart $V$ at
`X.w₀`, and assume that the Arthur element of the parameter vanishes. Write
`chartLift` for pullback along $V.\beta^{-1}$ followed by extension by zero off
the identity component. The private lemma `projected_factor` states that, for
every test $x$ on $X.G$,
$$
\texttt{packetAtZero}\bigl(X.\mathrm{full}(X.w_0)\bigr)
  \bigl(\texttt{chartLift}(V.\beta)(x^{\rm av})\bigr)
  = \sum_a X.\theta(x^{\rm av})_a ,\qquad x^{\rm av}=\texttt{outerAverage }V.c\ x .
$$
The key of $V$ identifies the parameter with a row `B.P k`. `tableCoordinates`,
applied to the surjectivity, measure, involution and fibre restriction data of
$V$, gives coordinates `U` whose chart is $V.\beta$, whose lift is
`tableConnectedTest B k V.β` and whose involution is $V.c$. Its field `U.reads x`
says that on each fibre of the connected labels `X.labels X.w₀` the sum of the
full characters at the lifted averaged test is the component index times the
connected value $X.\theta(x^{\rm av})_a$. The last clause of
`connectedDistribution`, applied to the presentation, packet, label map and
pairing compatibility of these connected labels and to the vanishing Arthur
element, sums the fibres and cancels the index: the connected value of the full
packet at that test is $\sum_a X.\theta(x^{\rm av})_a$. Rewriting the lift as
`chartLift` and the connected value by `packetAtZero_apply` gives the formula.

## The trace on the projected test

Take a finite tensor expansion $s(p,q)=\sum_i x_i(p)\,y_i(q)$ from
`SchwartzBruhat.exists_tensor_expansion`. The private lemma
`projected_expansion` shows
$$
s'(p,q)=\sum_i x_i^{\rm av}(p)\,y_i^{\rm av}(q),
\qquad x_i^{\rm av}=\texttt{outerAverage }V.c\ x_i,\quad
y_i^{\rm av}=\texttt{outerAverage }N.c\ y_i ,
$$
by unfolding the two averages into four values of $s$ with the factor $1/4$,
substituting the expansion and regrouping each summand. Hence $s'$ is the sum of
the tensors $x_i^{\rm av}\otimes y_i^{\rm av}$.

The private lemma `chart_tensor` shows that `pairExtension` along $\beta$ of a
pure tensor is the tensor of the two `chartLift`s: at a point of the product of
the identity components both sides are the product of the pulled back values,
and off it one of the two zero extensions vanishes. By linearity, by
`Distribution.tensor_apply_tensor` for the tensor distribution `productForm`,
by the equalities `X.full X.w₀ = P.pair.posPacket` and
`Y.full Y.w₀ = P.pair.negPacket` of the hypotheses and by `projected_factor` on
each factor with the vanishing Arthur elements above, the left side of the first
assertion becomes
$$
\sum_i \Bigl(\sum_j X.\theta(x_i^{\rm av})_j\Bigr)
       \Bigl(\sum_k Y.\theta(y_i^{\rm av})_k\Bigr).
$$
On the other side, $\sigma(s')$ is a sum over the pairs of connected labels
$(j,k)$ of the character of the external product at $s'$, each with weight one.
For each pair, `externalTrace`, applied to the expansion of $s'$ and to the
admissibility data of $X$, $Y$ and `A`, gives the character as
$\sum_i X.\theta(x_i^{\rm av})_j\,Y.\theta(y_i^{\rm av})_k$. Exchanging the
finite sums and expanding the product of the two sums over $j$ and $k$
identifies the two sides.

## The transfer coordinates

Let $\delta$ be a chart of the target group onto the ordered pair such that
every smooth target test is realized and the target distribution is
`productForm` after `pairExtension` along $\delta$. For each product test $s$,
choose a realization $\chi(s)$ of the pullback of $s$ along
$\beta^{-1}\circ\delta$. Its evaluation at $y$ is $s(\beta^{-1}(\delta y))$ by
construction. The value `T.value (χ s')` is the target distribution at the
evaluation of $\chi(s')$, that is at the pullback of $s'$; by the hypothesis on
$\delta$ it is `productForm` of the `pairExtension` along $\delta$ of this
pullback. The private lemma `same_extension` shows that this extension is
`pairExtension` along $\beta$ of $s'$, since $\delta$ cancels against its
inverse. The first assertion then gives
`T.value (χ s') = σ s'`.
