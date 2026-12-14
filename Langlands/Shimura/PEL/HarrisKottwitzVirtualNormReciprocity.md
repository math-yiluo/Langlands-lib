# Quadratic reciprocity for the virtual differences

For a quadratic number field $L$ and $d\in\mathbf Q^\times$, `normFailure`
counts one at a place $v$ when $d$ is not the norm of a unit of
$\mathbf Q_v\otimes_{\mathbf Q}L$, and zero otherwise.
`even_normFailure` proves that its sum over any finite set covering all
failures is even. This is the product formula for the quadratic norm sign
specialized to principal idèles.

Indeed, form the product of the single-place idèles of $d$ for the places
in the set. Dividing the principal idèle by this product gives a local
norm everywhere, hence an idèle norm. The product thus has trivial global
obstruction. Its sign is the product of the single-place signs. The local
kernel theorem identifies each factor with $(-1)$ raised to the local
failure count, proving evenness.

`finiteParity_of_normComparison` applies this formula when the virtual
changes away from $p$ pass their tests exactly where $d$ is a local norm,
and the test at $p$ passes exactly when the norm tests for $d$ at $p$ and
infinity agree. Take the support of the away changes and adjoin $p$ and
infinity. This covers all failures since the identity change passes the
test. Transport the tests along the completion isomorphisms and combine
the two extra contributions modulo two to obtain `FiniteParity`.
