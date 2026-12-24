# Joint trace span from two auxiliary comparisons

`HasKPCrossSpan p q x y Q` requires the vector with entries $p_k q_k$ to
belong to the complex span of the vectors with entries $x_{ik}y_{ik}$
for $i\in Q$. Both entries in a product must come from the same index.
The coefficients of the linear combination are common to all sample
points $k$. The lemma `of_sum` proves this for a summable expansion on a
finite sample. Indeed the finite partial sums belong to the span, which is
closed in the finite-dimensional space of vectors. Convergence follows
coordinate by coordinate.

`HasKPCrossComparison.span` refines the subtraction in
`KPFixedCentreCrossComparison`. Choose distinct places $b,w$, a finite
sample of test pairs $(g_k,f_k)$ and one tuple $z$ of selectors with
nonzero target traces. For each pair assume the product identity when
at least one of its two tests is retained. The weights and eligibility
predicate are common to all pairs. A match means equality of all test
values. At $b$ the selector must kill mismatches detected at $w$ by some
$f_k$, and conversely at $w$. Assume no eligible simultaneous match
survives the selectors outside the pair. Take $Q$ containing every
eligible simultaneous mismatch that survives these outside selectors
and has both traces nonzero for some sample pair.

Then `HasKPCrossSpan` holds for the target traces and the indexed traces
on this sample. Fix $z$ outside $b,w$ and absorb the product of the
outside factors into each weight, dividing by the outside target product.
Write $u_b,u_w$ for the target traces. For each $k$, add the comparison at
$(z_b,f_k)$ scaled by $u_b(g_k)/u_b(z_b)$ to the comparison at $(g_k,z_w)$
scaled by $u_w(f_k)/u_w(z_w)$. Subtract the comparison at $(g_k,f_k)$.
The target product remains once. A term matching at just one place cancels,
and a term missing at both contributes its negative original weight times
the product of its two traces. The excluded simultaneous matches have zero
weight. Apply `of_sum` with the resulting common coefficients. The argument
allows zero target traces on the sample and arbitrary complex weights.
