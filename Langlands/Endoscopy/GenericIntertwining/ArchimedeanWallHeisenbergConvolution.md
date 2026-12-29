# Polarized tests of the compact Heisenberg integral

This is a compact model calculation for a multipliable root in the rank-one comparison of AGIKMS, Appendix A.6, p. 151. It uses the central angle, weight $W_{m,s}$ and entry $h$ of `ArchimedeanWallHeisenbergMoments`. The compact matrix `chart` is

$$
U=\begin{pmatrix}h-1&hz\\-\overline{hz}&\bar h-1\end{pmatrix}.
$$

The identity $|h|^2(1+|z|^2)=h+\bar h$ gives determinant one, and the adjugate is the conjugate transpose. Thus the formula gives a continuous map to $\mathrm{SU}(2)$.

For $\Re s>0$ the operator `convolution` on continuous functions is

$$
(A_{m,s} f)(k)=4\int W_{m,s}(z,\theta) f(U^{-1}k)\,dz\,d\theta.
$$

The integral as a continuous function converges by the supremum norm bound on translates. For any Haar measure and the bilinear pairing $\langle g,f\rangle=\int gf$, `pairing_convolution` proves

$$
\langle P,A_{m,s} f\rangle=\operatorname{eigenvalue}(m,e,p,q,s)\langle P,f\rangle
$$

for $\Im s\ne0$ and $e$ of parity $m+1$. Here $P(k)=(kv)_0^p(kv)_1^q$ for any complex column $v$. Haar invariance moves the matrix to the test function as left multiplication by $U$. Write $(a,b)=kv$. Adding the original rows to the rows of $Ukv$ gives $h(a+bz)$ and $\bar h(b-a\bar z)$. The formula `translated` therefore applies to the translated moments of the linear functional integrating $f(Uk)$. The finite difference identity `unshift_rows` recovers the ordinary powers. This module concerns the compact model and presupposes no group quotient realization or normalized inversion.
