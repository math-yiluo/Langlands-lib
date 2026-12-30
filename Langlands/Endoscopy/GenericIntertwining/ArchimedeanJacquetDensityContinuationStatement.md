# Continuation of shifted integrals with a variable density

In the notation of `JacquetMomentSpaces`, write \(y=x+\delta_j\) for the
exponent at which a member \(L(x)\) of `ShiftedDual` acts. The condition
`HasJacquetDensity` gives a kernel \(K(y,n)\) with values in the algebraic
dual of the inducing representation. For \(x\) sufficiently deep in the
original cone,
\[
 L(x)F=\int K(y,n)(F(n^{-1}w))\,\chi(n)^{-1}\,d\mu(n),
 \qquad w=\texttt{c.long},
\]
with absolute convergence for every section. At these parameters the
density is continuous in \(n\) when paired with each smooth inducing
vector. Its value at the identity restricts to a continuous form on
smooth vectors in the span of the derivatives of \(\omega\) used in
`DerivedJacquetCone`. Globally \(y\mapsto K(y,1)\) is a finite sum of
fixed algebraic forms multiplied by complex differentiable scalar
functions.

`JacquetDensityContinuation` states that a family with such a density
satisfying the group Whittaker law on the original cone admits scalar
continuation on the cone in `DerivedJacquetCone`, assuming `GenericCell`.
Agreement in `ShiftedContinues` is tested at \(y\) for sufficiently deep
\(x\) for each flat profile.

This is an internal step in `DerivedJacquetContinuation`, motivated by
the ordinary Whittaker condition of `JacquetMomentGeneration`. In an
open-cell calculation each differentiated section contributes terms
with scalar exponent factors and zero Levi derivatives. The hypothesis
on \(K(y,1)\) isolates the parameter dependence needed for continuation.
It does not require the fixed forms in the finite sum to satisfy the
Whittaker law individually.
