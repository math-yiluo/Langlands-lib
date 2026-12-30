# Uniform support of bounded sums of Laurent evaluations

Arthur, *A stable trace formula III*, §5, pp. 65–68, passes from the
local character expansion (5.1) to a distribution supported on finitely
many points on the left of (5.2). The following algebraic criterion for
finite sampling is motivated by this step. It has an additional explicit
hypothesis on the lengths of the local character expansions.

Let \(\varphi_f\) be Laurent polynomials on a fixed complex torus,
indexed by an arbitrary set of tests. Suppose a family \((D_j)_{j\in J}\)
has expansions `EvaluationSum` of one common length \(n\),
\[
 D_j(f)=\sum_{k=1}^n c_{jk}\varphi_f(y_{jk}).
\]
The points and coefficients can depend on \(j\). Shorter expansions can
be padded with zero terms. Assume that for each \(f\) only finitely
many \(j\) give nonzero values.

`EvaluationSum.finite_visible` shows that only finitely many \(j\) give
nonzero values on **any** test. Indeed, inside the algebra of functions
on \(J\), adjoin to the complex constants the coefficient functions
\(j\mapsto c_{jk}\), the coordinates of the functions \(j\mapsto y_{jk}\)
and their reciprocal coordinates. There are finitely many generators,
so this algebra is Noetherian by the Hilbert basis theorem.
`laurent_comp_mem` checks membership after evaluation, first on monomials
and then on their linear span. Consequently all the functions
\(j\mapsto D_j(f)\) belong to this same algebra.

`finite_visible_of_noetherian` takes finitely many of these functions
generating the ideal spanned by the whole collection. Where they vanish,
every element of that ideal vanishes. The union of their supports is
finite by the pointwise hypothesis. Finally `EvaluationSum.finite_samples`
takes the union of the lists of points for the finitely many visible
indices. Vanishing of a transform at these points forces every \(D_j\)
to vanish on that test. No common degree bound on the transforms is used.
