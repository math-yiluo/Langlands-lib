# Derivatives of shifted moments

`IsTranslationSpace.leftDerivative` transfers the infinitesimal action of
`FiniteTranslationRepresentation` from coordinates back to the original
finite-dimensional space $E$ of functions on $G$. Write $d(X)$ for this
action. It respects brackets, and `hasDerivAt_op` identifies its matrix
coefficients with derivatives of translates. Point evaluation gives
$$
(d(X)e)(y)=\left.\frac{d}{dt}\right|_{0} e(\exp(-tX)y).
$$
The scalar derivative and the product rule on compact restrictions prove
`indDerivative_momentMul`. Infinitesimal translation of the product is the
sum of the products obtained by differentiating the coefficient and the
smooth input separately.

At the identity the split derivative of a smooth induced section acts by
$\nu+\rho_P$ and the nilradical derivative gives zero. The proofs use the
orbit computations of `ParabolicPair.inducedEvaluationRaw_split` and
`ParabolicPair.inducedEvaluationRaw_nil` from `ParabolicEvaluation` with
`hasDerivAt_ind_compact` for the smooth model.

For the moment $b_e$ of `ArchimedeanIntegralEvaluation`, let $D_\nu$ denote
the infinitesimal action on the input at $\nu+\delta$. The integral family
is continuous and intertwines translations, so the product rule and evaluation
of the target derivatives yield
$$
\begin{aligned}
b_{d(H)e}(\nu)&=(w\nu+\rho_Q)(H)b_e(\nu)-b_e(\nu)\circ D_\nu(H),\\
b_{d(N)e}(\nu)&=-b_e(\nu)\circ D_\nu(N).
\end{aligned}
$$
Here $H$ belongs to the split part of $Q$ and $N$ belongs to its nilradical.
The identities hold for all parameters with the zero extension used in
`integralFamily`.
