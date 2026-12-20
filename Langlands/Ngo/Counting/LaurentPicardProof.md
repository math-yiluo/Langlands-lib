# Laurent expansion and the neutral projection

`laurentPicard` proves `LaurentPicardStatement`. For a finite field $k$
and an algebraic closure $K$ of $k$ in the same universe, write
$F=k((X))$, $L$ for the completed maximal unramified extension of $F$,
and $E=K((X))$. This comparison concerns the groups of points in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.2.3, p. 143. The
projection to the quotient for the neutral model occurs in Lemma 3.9.3,
p. 51, and in the proof of Corollary 8.2.10, p. 150. The comparison in
Laurent coordinates is an internal step. The identification of a kernel
with a geometric connected component is a separate question.

The generic-point triangle reduces by contravariance of `Spec` to equality
of two ring maps from $\mathcal O_E$ to $E$. Write an element of the
valuation ring as the image of a power series under
`powerSeriesEquivIntegers`. Applying the inverse isomorphism and then
including into $E$ gives precisely the underlying Laurent series.

`unramifiedLaurentField` supplies a single $F$-isomorphism $e:L\to E$
identifying the valuation rings, before any lift of geometric Frobenius
is chosen. For every such lift, `completedFieldAut_integer` gives the
integrality condition on the completed action $\sigma$. By
`completed_geometric`, $\sigma$ is the inverse of completed arithmetic
Frobenius. The inverse-action formula of `unramifiedLaurentField` gives
$$
  (e(\sigma x))_n = \operatorname{Frob}_{k}^{\mathrm{geom}}((e x)_n)
  \qquad (x\in L,\ n\in\mathbb Z).
$$
Conjugating by $e$ defines $\tau=e\sigma e^{-1}$ on $E$. By surjectivity
of $e$, the formula describes $\tau$ on every Laurent series, and the
integrality conditions on $e$ and $\sigma$ transfer to $\tau$.

For every integral model $M$ of the commutative generic group,
`picardTransport` gives a quotient equivalence $q$ intertwining the two
actions. When $M$ is smooth with geometrically connected fibres and
$D$ is a bounded torus model of the same group, apply `picardTransport`
also to $D^0$, the neutral model, to obtain $r$. By
`neutralProjection_class`, the projections $p_L$ and $p_E$ take a
representative to its class in the neutral quotient. Naturality for
these maps gives $r\circ p_L=p_E\circ q$ with the same $q$ for every
such $D$.
