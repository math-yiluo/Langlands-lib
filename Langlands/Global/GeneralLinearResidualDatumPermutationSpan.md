# Interpolation of intermediate block intertwiners

Fix a cuspidal datum and a block permutation $w$. On the singleton planes
let $M_w(x)$ be the function `permutationOutput` obtained by applying
`datumPermutationOperator` to the section at the parameter with real and
imaginary coordinates $x$. For real $A$, `permutationSpan` is the complex
span of the $M_w(x)$ with all ordered real gaps strictly greater than $A$.
Increasing $A$ shrinks the span.

For a datum with a Gram contour, trivial split-centre characters and a
cuspidal datum section, `exists_finiteDimensional_permutationSpan` proves
that some such span is finite dimensional. The proof uses the standard
block conjugation and retraction to apply `intertwiningFiniteSpan` to the
permuted target. The induced form condition comes from the section theorem.
`exists_gap_regularAt` and invariance of regularity under imaginary shifts
put all the indicated parameters in its region of validity.

For any prescribed $A_0$, `exists_permutationInterpolation` gives $T\ge A_0$,
points $p_j$ on the adelic group and functions $v_j$ in the span for $A_0$
such that for gaps greater than $T$ and every group element $y$,

$$M_w(x)(y)=\sum_j M_w(x)(p_j)v_j(y).$$

Indeed, take the maximum of $A_0$ and the finite dimension threshold.
`exists_interpolation_in_submodule` applies `EisensteinJet.exists_evaluationEquiv`
to the inclusion of that smaller span and pulls back the coordinate basis.
This keeps the interpolation vectors in a span of actual outputs so that
linear identities on those outputs apply to them as well.
