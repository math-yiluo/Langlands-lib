# The Tate factor on the unitary strip

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 55–56, (FE), and its use on pp. 58–59 in Proposition 2.7.3. The registered PDF is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

`Langlands.Endoscopy.TateRecovery.tateGamma` applies `LocalFactor.ordinaryGamma` from [ArthurGamma](ArthurGamma.md) to the actual abelian L-factors and Gauss epsilon of a finite extension $F$ of $\mathbb Q_p$ with its supplied `TopologicalData`. Thus the expression is

$$
\gamma(s,\chi,\psi)=\varepsilon(s,\chi,\psi,\mu)
\frac{L(1-s,\chi^{-1})}{L(s,\chi)}.
$$

The expression represents the meromorphic formula. Its totalized values at poles carry no assertion about continuation. The formula uses the given additive Haar measure $\mu$ throughout.

`TateStripStatement F T` specializes (FE) to a unitary character $\chi$ of $F^\times$, a nontrivial continuous unitary additive character $\psi$, self-dual $\mu$ and $0<\Re(s)<1$. It asks for regularity of both L-values, equality with `PadicAbelian.gammaValue` at the resulting `GammaRegularPoint`, nonvanishing of gamma, and for every Schwartz–Bruhat $\varphi$ absolute convergence on both sides of

$$
 Z(1-s,\chi^{-1},\widehat\varphi)=\gamma(s,\chi,\psi) Z(s,\chi,\varphi).
$$

The positive kernel is $\psi(xy)$. The additive form `PadicAbelian.zeta` incorporates $|x|^{-1}$ in the integrand, as in [the multiplicative measure comparison](TateRecoveryPadicZeta.md). Unitarity places both arguments in their respective convergence half-planes. The regularity and nonvanishing clauses make explicit the conditions for dividing by the factor in the proof on p. 59. This module states the specialization. It makes no assertion of convergence of both original integrals beyond the strip.
