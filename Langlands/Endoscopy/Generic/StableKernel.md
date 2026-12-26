# The stable kernel sum for identity endoscopy

This is a derived input for the Fourier comparison in AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3, pp. 184–185. It uses the ordinary pointwise
comparison of `LieKernel.Comparison` on a single Lie algebra.

Let \(H\) be an affine group scheme locally of finite type over a
nonarchimedean local field of characteristic zero, with algebraic
closure \(K\). `identityLieData` takes all regular elements as rows,
relates \(y\) to \(x\) when they are conjugate over \(K\), and
sets the factor equal to the indicator of this relation.

`StableKernelStatement` assumes `OrdinaryComparison` for these data
and the same kernel \(Q\) on both sides. Let \(y\) be regular and
let \(Y\) represent the rational conjugacy classes in its stable
class. For stably conjugate regular \(w,v\), the conclusion is
\[
 \sum_{a\in Y}\widehat i_Q(a,v)
 =
 \sum_{a\in Y}\widehat i_Q(a,w).
\]
Thus the stability of the target column in `WeylRowsStatement`
follows from this comparison when the row parameter is regular.
The hypothesis is an identity of Lie algebra kernels. It involves
no packet or representation character.
