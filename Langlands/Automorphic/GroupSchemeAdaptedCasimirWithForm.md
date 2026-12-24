# The adapted Casimir for a prescribed rational representation

For a smooth group scheme over a number field \(F\) with affine
underlying scheme and a matrix representation \(\tau\) over \(F\),
`adelicRealTraceForm` is the real bilinear form
\[
 B_\tau(X,Y)=\sum_{v\mid\infty}
    \operatorname{Re}\operatorname{tr}(d\tau_v(X)d\tau_v(Y)).
\]
Here the differential includes projection from the infinite adelic
points to the place \(v\).

For connected reductive \(G\), a closed embedding \(\tau\) and a maximal
compact subgroup \(K_\infty\), `adelicAdaptedCasimirWithForm` produces
a finite spanning family \(X_i\) of the real Lie algebra and a subset
\(J\) of its indices. For \(j\in J\) the vector \(X_j\) is the derivative
at zero of a smooth curve in \(K_\infty\) through the identity. In the
complex enveloping algebra the element
\[
 \sum_i X_i^2-2\sum_{j\in J} X_j^2
\]
satisfies `SignedCartanCasimir.IsComplexCasimir` for \(B_\tau\).

The proof refines the construction in `GroupSchemeAdaptedCasimirProof`.
At each infinite place it applies `exists_starStable_conjugate` to the
base change of \(\tau\), retaining the matrix \(b_v\) of the change of
basis. The resulting representation \(R_v\) has closed, polynomially
defined, adjoint-stable image. Compact conjugacy gives \(a_v\) in that
image making the projection of \(K_\infty\) unitary under
\(\phi_v=a_v^{-1}R_va_v\).

The placewise Cartan involutions assemble to a smooth involution on
the infinite adelic group. Smoothness follows in the realization charts
from smoothness of inversion and multiplication by constant matrices.
The product of the corresponding unitary subgroups is compact and
contains \(K_\infty\), hence equals it by maximality. Thus fixed points
belong to \(K_\infty\). If the differentials of all the \(\phi_v\) kill
a tangent vector, conjugating back gives vanishing derivatives of the
realization entries, so `eq_zero_of_zeroDeriv_realization` kills the vector.

`AdaptedCasimirAssembly.exists_adapted_casimir_with_form` now gives the
family, curves and Casimir for the trace form of the \(\phi_v\). At each
place the total change of basis is \(a_v^{-1}b_v\). The lemma
`matrixDifferential_conj` differentiates each entry using a continuous
linear combination of entries. Then `trace_matrixDifferential_conj`
cancels this change of basis by cyclicity of trace. The base change
formula for matrix evaluation identifies the original place matrices
with those of \(\tau\), so the resulting form is \(B_\tau\).
