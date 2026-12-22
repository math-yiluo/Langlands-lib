# Nilpotent operators of bounded order and the Euler element

These are positive characteristic variants of the arguments in
`Langlands.LinearAlgebra.NilpotentCommutatorProduct` and
`Langlands.Algebra.JacobsonMorozov`. Let \(k\) be a field of characteristic
\(p>0\). The bounds below ensure that each scalar used as a divisor is a unit.

## The product lemma

For endomorphisms \(A,B\) of a vector space, put \(C=AB-BA\). Assume
\(AC=CA\) and \(A^N=0\) with \(N<p\). Then
`nilpotentCommutatorProduct_of_pow_eq_zero` proves that \(T=AB\) is nilpotent.
Commuting \(B\) past a power of \(A\) gives
\[
A^{m+1}B=BA^{m+1}+(m+1)CA^m.
\]
For \(x=A^m u\) in \(\ker A\) and \(m<N\), this puts \(Cx\) in
\(\operatorname{im} A^{m+1}\) by division by \(m+1\). Since \(C\) preserves
\(\ker A\), it follows that \(C^N\) kills that kernel. On
\(\ker A^{m+1}\) we have \(A^mT=(m+1)CA^m\), and \(T\) preserves this
kernel. Iterating shows that \(T^N\) maps \(\ker A^{m+1}\) into
\(\ker A^m\). Consequently \(T^{N^2}=0\).

## The square of the adjoint action

Let \(L\) be a finite-dimensional Lie algebra over \(k\) and \(A=\operatorname{ad}e\).
Assume \(A^n=0\) with \(n<p\). If the Killing form is nondegenerate,
`mem_range_ad_sq_of_pow_eq_zero` proves \(e\in\operatorname{im} A^2\).
Indeed \(A\) is skew-adjoint, so the range of \(A^2\) is the orthogonal
complement of its kernel by rank-nullity. For \(y\in\ker A^2\),
\([A,[A,\operatorname{ad}y]]=0\). The product lemma makes
\(A\operatorname{ad}y\) nilpotent, so its trace, the Killing pairing of
\(e\) and \(y\), vanishes.

## Completing an Euler element

Assume \(e\ne0\), \(A^n=0\), \(n+1<p\), \(h=Af_0\) and \([h,e]=2e\).
`exists_isSl2Triple_of_euler_mem_ad_range_bounded` supplies \(f\) giving
an \(\mathfrak{sl}_2\)-triple \((h,e,f)\). This step uses no Killing form
hypothesis.

Write \(H=\operatorname{ad}h\), \(B=\operatorname{ad}f_0\), and \(T=H+2I\).
Since \(AT=HA\), \(T\) preserves \(\ker A\) and \(Tf_0\) lies there.
If \(Ax=Tx=0\), prove \(x\in\operatorname{im}A^m\) up to \(m=n\).
For the induction step take \(x=A^m y\). The identity
`pow_succ_mul_eq_of_sl2_pair` for \([A,B]=H\) and \([H,A]=2A\) gives
\[
A^{m+1}By=(m+1)(-2-m)x.
\]
Both factors are units for \(m<n\), so \(x\) belongs to the next image.
At \(m=n\) this forces \(x=0\). Thus \(T\) is injective and hence surjective
on \(\ker A\). Subtracting a preimage there of \(Tf_0\) from \(f_0\)
gives \(Af=h\) and \(Tf=0\), as required.
