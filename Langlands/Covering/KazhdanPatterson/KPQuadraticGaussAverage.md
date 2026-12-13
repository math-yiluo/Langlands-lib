# A rank bound for averaging in an irreducible representation

`QuadraticGauss.average` abstracts the algebra of the square-class sum in the
local double cover of GL₂. Its proof is an elementary orbit argument. The
operators $W(a)$ multiply according to the abelian group law and $W(a^2)=1$.
They therefore descend to the finite quotient by squares. Multiplication by
$W(a)$ on either side permutes the terms of their sum $E$, so $E W(a)=W(a) E=E$.

If $E$ is nonzero, choose a nonzero $w$ in its range. Irreducibility implies
that the vectors $\rho(b)w$ span the representation. For each $b$ the hypothesis
gives one of two possibilities.

* If $\rho(b)=cW(a)$, then $E\rho(b)w=c Ew$.
* If $W(a)\rho(b)=c\rho(b)W(a)$ with $c\ne1$, then $E\rho(b)w=c E\rho(b)w$,
  so the vector vanishes.

Thus after any linear map $R$ the range of $RE$ lies in the span of $R Ew$.
The zero case is immediate. The conclusion is a bound of one on complex
`finrank` and requires no choice of basis.
