# Orthogonal complements from finite-dimensional polynomial kernels

Let \(B\) be a sesquilinear form for which \(B(v,v)=0\) implies \(v=0\),
and let \(T\) be self-adjoint for \(B\). Suppose every vector is killed
by a monic polynomial in \(T\) and each such polynomial has
finite-dimensional kernel. Given a \(T\)-invariant subspace \(U\),
`isCompl_orth_of_finite_polynomialKernels` proves
\(V=U\oplus U^\perp\) algebraically.

For \(v\) killed by \(p(T)\), project onto \(U\cap\ker p(T)\).
To test the residual vector against \(w\in U\) killed by \(q(T)\),
project the residual vector onto \(U\cap\ker q(T)\).
That projection commutes with \(T\) by self-adjointness, so its value is
also killed by \(p(T)\). The residual vector is orthogonal to the
projection, and the defining property of the projection then forces its
value to be zero. In particular the residual vector is orthogonal to \(w\).
`orthProjectionOfFinitePolynomialKernels` is the linear projection along
this algebraic orthogonal complement.

`hasInvariantComplements_of_finite_polynomialKernels` applies this result
to simultaneous group and Lie actions. The operator \(T\) must preserve
the Lie-invariant subspaces. The group may scale the form by a scalar
for each group element, as happens after adding a nonunitary central
character to a unitary action. The Lie operators have adjoints up to
scalars. These two properties make \(U^\perp\) invariant for both actions.
