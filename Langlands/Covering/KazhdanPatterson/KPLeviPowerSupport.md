# Goodness and powers in a standard Levi

For an ordered block decomposition $B$ of $r$, `KPTraceCoverData.goodLevi`
tests goodness of the rational lift of the block diagonal image of $g\in M(K)$
against the preimage of $M(\mathbb A_K)$. Every such element whose projection
commutes with the projection of the lift must commute with the lift itself.

For $r>1$ and `KPMezoAssumptionOne n r c`, `goodLevi_iff_good` identifies
this condition with goodness in the full cover. Indeed, by
`good_iff_doubleCentralizer` it suffices to test projections in the double
centralizer. Those projections commute with the block scalars because the
projection of the rational lift is block diagonal. A matrix commuting with all
block scalars is block diagonal over any commutative ring in which $2$ is a unit.
Take the scalar equal to $2$ on one block and $1$ elsewhere. At each off-block
entry in that block row the commutation relation reads $2u=u$. This works for
the adele ring since $2$ is already invertible in the number field.

Under the same hypotheses, `goodLevi_iff_pow` identifies goodness in the Levi
with being an $n$th power in $M(K)$. The ambient `charpolyPower_of_good`
supplies a rational root commuting with the centralizer of the matrix, hence
with all block scalars. The same entrywise test puts this root in the Levi,
and injectivity of the block embedding gives the power equation there.
Conversely the embedding preserves powers and `good_iff_pow` gives ambient
goodness. This deduction uses the hypothesis on the ambient rank even when
some blocks have size one.
