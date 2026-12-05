# Continuity of pointwise isometries on \(L^2\)

`Langlands.continuous_isometryFamilyLp` gives joint continuity in the parameter
and the vector for a family of pointwise linear isometries on \(L^2(X,\nu;F)\).
The parameter space is first countable. For each parameter \(y\), the operator
field \(M(y,\cdot)\) is almost everywhere strongly measurable and consists
almost everywhere of linear isometries on \(F\). On a common conull set of
points \(x\), the map \(y\mapsto M(y,x)v\) is continuous for each \(v\in F\).

For a fixed \(L^2\) vector \(\phi\) and a base parameter \(y_0\), the square of
the norm of \(M(y,x)\phi(x)-M(y_0,x)\phi(x)\) is bounded almost everywhere by
\(4\|\phi(x)\|^2\). The dominated convergence theorem gives continuity of its
integral in \(y\). Taking the square root gives continuity of the \(L^2\) norm
of the difference. The induced operators are isometries by
`Langlands.isometryFamilyLp`, so their common Lipschitz bound gives joint
continuity.
