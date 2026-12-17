# The modified gamma normalization for SL₂

AGIKMS v3, pp. 24–25, defines $R=r^{-1}J$ using Arthur's modified gamma
factor. In split SL₂ the single positive root contributes the identity
extension $F/F$ with Langlands factor one. The dual of the negative root
space in the normalizing factor is the positive root space in the dual
group. Its weight on the dual torus is the primitive coroot of SL₂. In
the parameter of §2.7, pp. 58–59, this gives one Tate factor at $s$.
Thus on the domain of convergence

$$
R(s)=\gamma_A(s,\chi,\psi)J(s),\qquad
\gamma_A(s,\chi,\psi)=\epsilon(s,\chi,\psi)L(1+s,\chi)/L(s,\chi).
$$

`normalizedR` uses the expression $\epsilon(s,\chi,\psi)L(1+s,\chi)J_0(s)$
with `regularizedJ` from `SL2Continuation`. This cancels the common Euler
factor before specialization. For example $L(s,1)$ has a pole at zero.

`NormalizationStatement` takes $\chi$ unitary and the measure self-dual.
It states agreement on $\Re s>0$ and in meromorphic germs on families,
regularity at zero and the intertwining property for $\Re s>-1$. On
$-1<\Re s<1$ the two shifted factors are finite and nonzero and the
asserted functional identity is

$$
\Omega(-s,\chi^{-1})R(s)=
\frac{L(1+s,\chi)}{L(1-s,\chi^{-1})}\Omega(s,\chi).
$$

For $\chi^{-1}=\chi$ at $s=0$ the ratio is one. This is the split rank-one
Whittaker preservation input to Theorem 1.8.1 (1), p. 27. This module
states the specialization and the analytic assertions without proof.
