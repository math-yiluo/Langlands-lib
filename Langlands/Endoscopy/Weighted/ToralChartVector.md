# One diagonalizer for a toral chart

Suppose a geometric element $m$ conjugates the inclusion of $T$ to that
of $U$ through an isomorphism $d$ of the two tori over the separable
closure. Given a character chart $e$ of $U$, pull it back along $d$ to
obtain a chart of $T$. Then `ConjugatesTori.adjoint_chartVector` proves
that $\operatorname{Ad}(m)$ sends the vector in the pulled back chart
to the vector with the same values in the chart $e$, for every tuple
of values.

First differentiate the conjugation equation. The action of the inner
automorphism on the Lie algebra of the base change agrees with the adjoint
action on the original Lie algebra with extended coefficients. This gives
`ConjugatesTori.tangent`. Next, evaluating a character after the differential
of $d$ gives the evaluation of the pulled back character. The two torus
vectors therefore agree by character separation.

For a local Levi, `diagonalVector` is the linear map determined by its
pinned chart. `diagonalizes_iff` expresses the diagonalization condition
as an equality with this vector by uniqueness and existence of the
torus lift. Thus `Diagonalizes.chartVector_eq` identifies the vector in
the pulled back chart at the original parameter with the scalar extension
of the given rational representative, by cancellation of the adjoint action.
