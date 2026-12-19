# Evaluation of the intertwined tensor section

`Langlands.Endoscopy.SU21.TestEvaluationStatement` states the evaluation
in the proof of Proposition 2.7.4 of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §2.7, pp. 61–62, before the last
use of quadratic induction. The source is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic extension of $p$-adic fields with the module
topology. Use self-dual measures for $\psi$ on $F$, $\psi_E=\psi\circ
\operatorname{Tr}_{E/F}$ on $E$ and $\psi\circ\beta$ on the trace-zero
line. Take unitary $\chi,\mu$ and $0<\Re s<1/2$. Write
$\kappa=\chi\widetilde\mu^{-1}$, $\chi_0=\chi|_{F^\times}$ and
$\rho(x)=\chi(x\bar x)$. A section $f$ with open-cell values
$\varphi(b)h(c)$ is allowed whenever both factors are Schwartz–Bruhat
and $\widehat\varphi$ has compact support disjoint from zero.

The assertion includes convergence of every inner integral and integrability
of the resulting twisted outer integrand for the Whittaker integral of $Jf$.
With both sides given by the iterated integrals it reads

$$
 \Omega(Jf)=\frac{\gamma_F(2s,\chi_0,\psi)}
 {\gamma_E(s,\kappa,\psi_E)\,\gamma_E(2s,\rho,\psi_E)}\Omega(f).
$$

In relating the central average to this identity, the dual zeta integral
at $1-2s$ uses $\rho^{-1}$ as in (FE) on p. 56 and
`TateRecovery.translatedZeta`. The intermediate displays on pp. 61–62
write $\widetilde\chi_0$ there without the inverse. Evaluation at $-1$
contributes no character factor because $\rho(-1)=\chi(1)=1$.
