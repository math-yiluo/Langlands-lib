# The open-chart integral on SL₂

`Langlands.Endoscopy.SL2.ChangeOfVariablesStatement` isolates the substitution
in AGIKMS v3, §2.7, proof of Proposition 2.7.3, pp. 58–59. It states the
identity and absolute convergence for a unitary character and $\Re s>0$,
with arbitrary additive Haar measure $dx$. The statement uses the actual
chart and zero extension in `SL2Model`.

For $x\ne0$, the bottom row of $u(x)u(b)$ is $(x,xb-1)$, so the integrand is
$\chi(x^{-1})|x^{-1}|^{s+1}\phi(b-x^{-1})$. After absorbing one power
into $d^\times x=dx/|x|$, set $a=-x^{-1}$. Inversion and multiplication by
$-1$ preserve this multiplicative Haar measure. The resulting expression is

$$
(J f_\phi)(u(b))=\chi(-1)Z(s,\chi,\phi_b),\qquad \phi_b(a)=\phi(a+b).
$$

Here the right side uses `PadicAbelian.zeta` with the same $dx$ and the
density included in the integrand. Self-duality and the support restriction
on the Fourier transform play no role in this substitution. This file states
the result without proving it.
