# Negative-frame factorization in split signature

Let \(J=\operatorname{diag}(1,-1)\) on the direct sum of the positive
and negative coordinate spaces. Write \(b=g_{12}\) and \(d=g_{22}\)
for the blocks of the negative frame. The lower-right block of
\(g^*Jg=J\) gives \(d^*d=1+b^*b\), so \(d\) is invertible.

`signatureFrameUnitary` is the left polar factor
\(v=(dd^*)^{-1/2}d\). `signatureBoostCoordinate` is \(B=bv^*\).
The identity \(vv^*=1\) follows by squaring the positive root of
\(dd^*\). Conjugating \(d^*d=1+b^*b\) by \(v\) identifies
\((dd^*)^{1/2}\) with \((1+B^*B)^{1/2}\) by uniqueness of the positive
root. `signatureNegativeFrame_factor` gives these identities in the
form \(b=Bv\) and \(d=(1+B^*B)^{1/2}v\).

Write \(P(B)\) for `signatureBoostMatrix B`.
`exists_signatureBoost_factor` proves \(g=P(B)\operatorname{diag}(u,v)\)
with \(u\) and \(v\) unitary. Lean computes the right blocks of
\(JP(B)Jg\) as \(0\) and \(v\) by the block identities for \(P(B)\).
The signature equation for this product then forces its lower-left
block to vanish and its upper-left block to be unitary.
`signatureBoostMatrix_mul_blockDiagonal_preserves` verifies the
signature equation for these products. The theorem
`signatureBoostCoordinate_mul_blockDiagonal` recovers the original
rectangular coordinate by evaluating the left polar factor of
\((1+B^*B)^{1/2}v\).
