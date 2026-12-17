# Codimension from simultaneous evaluation at moving points

`Langlands.AlgebraicGeometry.movingPointIncidence` proves
`MovingPointIncidenceStatement` from `ConfigurationField`.
The statement isolates the incidence estimate in the moving-point argument
described there. Flatness of simultaneous evaluation and the individual
block bounds are hypotheses.

Apply `configurationField` from `ConfigurationFieldProof` over the base
point $b \gg a$. This gives an
algebraically closed field $K$ mapping to $\Omega$, a descent of the
marked points, and the projection estimate on $A_K$. The evaluation
hypothesis for this descent supplies a flat morphism $e$ and the local
inequalities. Let $z$ be the image of the unique point of
$\operatorname{Spec}\Omega$ under the lift of $b$ to $A_K$. Evaluating
`pullback.lift_fst` at that point identifies $\mathrm{pr}_A(z)$ with the
scheme point represented by $b$.

Write $p_i$ for `blockProjection K J i`. Sum the local inequalities,
apply `blockCoheight` at $e(z)$ and `coheight_apply_le_of_flat` at $z$,
then use the projection estimate to obtain

$$
\sum_i d_i + n
= \sum_i (d_i+1)
\leq \sum_i \operatorname{coht}(p_i(e(z)))
\leq \operatorname{coht}(e(z))
\leq \operatorname{coht}(z)
\leq \operatorname{coht}(\mathrm{pr}_A(z)) + n.
$$

The right summand $n$ is finite, so `ENat.add_le_add_iff_right` cancels it
even when a coheight is infinite. For $n=0$ the same computation uses
empty sums.
