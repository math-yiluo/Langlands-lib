# A large subspace estimate for accretive operators

`HasAccretiveSpectrumBound D R` says that $\operatorname{Re}\langle x,Dx\rangle\ge 0$
for every $x$ in a complex inner product space and that all eigenvalues of
$D$ have modulus at most $R$. In finite dimension $n$ and for $R>0$,
`HasAccretiveSpectrumBound.exists_subspace` supplies a subspace $V$ with

$$n\le 2\dim V,\qquad \|Dx\|\le (1+R)^2\|x\|\quad (x\in V).$$

This elementary estimate is motivated by radial differentiation on spans
of growing exponentials with a boundary Gram identity. It requires neither
an orthogonal eigenbasis for $D$ nor a bound on the separation of its eigenvalues.
The subspace need not be invariant under $D$.

Put $T=1+D$ and $B=1+R$. Accretivity gives
$\|Tx\|^2\ge\|x\|^2+\|Dx\|^2$. The eigenvalues of $T$ have modulus at
most $B$, so factoring the characteristic polynomial gives $|\det T|\le B^n$.
Consequently the eigenvalues of $T^*T$ are all at least one and their
product is at most $B^{2n}$. At most half of them can exceed $B^4$.
In an orthonormal eigenbasis of $T^*T$, take the kernel of the map reading
these exceptional coordinates. Rank-nullity gives the dimension estimate,
and expanding $\langle x,T^*Tx\rangle$ in this basis yields the claimed norm bound.
