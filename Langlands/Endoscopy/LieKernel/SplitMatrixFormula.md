# Fourier transform of a split orbital integral

Write $D(p,s)=\operatorname{diag}(p,s)$, and let $U(p,s,r)$ be the upper triangular
matrix with that diagonal and upper right entry $r$. Use the unipotent and compact
coordinates of [SplitMatrixOrbital](SplitMatrixOrbital.md) and the self-dual measure
$\lambda$ of [SplitMatrixFourier](SplitMatrixFourier.md).

`exists_torusMeasure` uses coherence at the identity to take the stabilizer
measure at $D(0,1)$ as a common measure $dt$ for all regular diagonal matrices.
More precisely, the measures have equal images in $G(F)$. Write $C$ for
`iwasawaConst ψ dt`. For $p\ne s$, changing variables $r=(p-s)u$ in the
unipotent integral gives $|p-s|_F^{-1}$. The half-discriminant cancels this
factor, yielding `J_diag`,

$$
 J(D(p,s),f)= C\int_F\int_K f(k^{-1}\cdot U(p,s,r))\,dg(k)\,d\lambda(r).
$$

The measure on $K$ is the restriction of the given Haar measure. For the trace
pairing and $a\ne b$, `J_hat_diag` applies this formula to $\widehat f$. Fourier
equivariance moves conjugation by $k^{-1}$ to the original test. Integration of
the Fourier transform along the upper triangular line then gives a triple integral
of $\psi(ap+bs)f(k^{-1}\cdot U(p,s,r))$.

The same integral in the other order comes from substituting `J_diag` into the
right side below. The set $p=s$ is null by non-atomicity of $\lambda$ and the
product measure formula. The required integrability follows from `integrable_conj`
by reading off the upper triangular entries and using the unit modulus of $\psi$.
Thus Fubini gives `J_hat_split`,

$$
 J(D(a,b),\widehat f)=
   \int_{F^2}\psi(ap+bs)J(D(p,s),f)\,d\lambda(p)\,d\lambda(s).
$$

The common factor $C$ occurs on both sides of the comparison. No choice of a
particular ambient Haar measure enters the result.
