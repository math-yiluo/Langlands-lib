# Evaluating Hilbert–Schmidt maps into complex L²

`HilbertSchmidtEvaluationConverseStatement` states that a Hilbert–Schmidt
operator $A$ into $L^2(\mu;\mathbb C)$ admits pointwise evaluations by
continuous linear functionals $k(x)$ on the domain. Their squared norms
agree almost everywhere with an integrable real function. For each input
$z$, $x\mapsto k(x)z$ represents $Az$. The null set for the latter equality
may depend on $z$.

This is the converse direction of the qualitative criterion in
`HilbertSchmidtDominatedEvaluationStatement`. It follows from the Hilbert
basis definition of `IsHilbertSchmidt`, countability of the indices with
nonzero images, Tonelli summation and the Riesz representation theorem.
It permits the use of Hilbert–Schmidt smoothing on a fixed subspace as an
evaluation estimate without assuming separability of the entire space.
