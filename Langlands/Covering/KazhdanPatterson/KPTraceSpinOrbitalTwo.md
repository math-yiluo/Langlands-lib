# Orbital transfer for the real spin cover in dimension two

`realSpinSignTwo` is the sign occurring in the principal lift of the square in
`KPTraceSpinDiagonal`. It is negative exactly when the determinant is positive
and the trace is negative. The definition and proof here specialize the real
spin orbital criterion of `KPTraceSpinOrbitalIdentity` to dimension two.

`kpTraceRealRootSign_two` identifies this sign with the contribution of the
unique unordered pair of eigenvalues. Their sum and product are the trace and
determinant, as seen after complex diagonalization. If the roots are conjugates,
the determinant is positive and the trace is twice the real part of either
root. Otherwise the vanishing of the imaginary parts of the sum and product
forces both roots to be real. A positive product and negative sum then detect
two negative roots.

For distinct squared eigenvalues, the trace is nonzero. The trace of the
square plus twice its central radius is strictly positive, by the formula
$\operatorname{tr}(x^2) = \operatorname{tr}(x)^2-2\det(x)$ and
$\operatorname{radius}(x^2)=|\det(x)|$. Thus `IsAbelPair.signed_square_two`
applies `IsAbelPair.principal_two` to the principal lift of the square.
Conjugation preserves both inputs of the sign, so the same identity holds on
all representatives of the centralizer quotient.

`kpTrace_regular_square_of_diagonal` checks regular semisimplicity of the square
in any dimension by mapping the characteristic polynomial to the complex
numbers. In dimension two, `realSpinOrbitalIdentity_two` then applies the
split or elliptic classification. In the split case, `split_power_orbital`
gives a common multiple of triangular integrals for powers one and two, and
`integral_triangle_halfTransfer` equates those integrals. In the elliptic case,
`elliptic_square_orbital` gives the weighted equality directly. The quotient
measure can be any regular measure invariant under right translation.
