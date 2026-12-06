# The trace-zero Casimir and the two compact weight signs

For an \(\mathfrak{sl}_2\) triple \(h,e,f\), `casimir` is the enveloping
algebra element \(h^2+2(ef+fe)\). The `casimir_mem_center` calculation
commutes it with each of \(h,e,f\) using the triple relations. If every
Lie element is a linear combination of the triple plus a central
element, it then commutes with every Lie generator. On a nonzero
finite-dimensional complex module where this element acts by a scalar
\(c\), `casimir_scalar_nonneg` evaluates it on a primitive highest-weight
vector. Its \(h\)-weight is a natural number \(m\), and the evaluation
gives \(c=m(m+2)\), so \(\operatorname{Re}(c)\ge 0\).

Write \(H,E,F\) for the action of the three Lie elements. For a real-weight
vector \(Hv=rv\) and for \(E\) adjoint to \(-F\), `root_norms` takes
real parts of the inner products of the commutator and Casimir identities
with \(v\). The resulting identities are
\[
4\lVert Ev\rVert^2=(r^2+2r-\operatorname{Re}(c))\lVert v\rVert^2,\qquad
4\lVert Fv\rVert^2=(r^2-2r-\operatorname{Re}(c))\lVert v\rVert^2.
\]
An operator whose commutator with \(H\) is \(d\) times itself shifts the
weight by \(d\), by `weight_shift`.

`weightSpan` is the supremum of the eigenspaces whose real weights satisfy
a predicate. When \(H\) is symmetric, eigenspaces at different weights
are orthogonal, so a span for one predicate lies in the orthogonal
complement of the span for a disjoint predicate. `weightSpan_le_orthogonal`
records this inclusion, which also implies disjointness.
`exists_weight_vector` uses the finite-dimensional spectral theorem on
the restriction of \(H\) to a nonzero invariant subspace to obtain a
nonzero vector of real weight. These calculations are used with the
positive and negative weight predicates in the rank-two packet proof.
