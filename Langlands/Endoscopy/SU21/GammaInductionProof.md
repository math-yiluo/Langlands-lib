# Proof of the quadratic induction of Tate gamma factors

The module `Langlands.Endoscopy.SU21.GammaInductionProof` proves
`Langlands.Endoscopy.SU21.gammaInduction : GammaInductionStatement F E TF TE`.
`GammaInductionStatement` is stated in `Langlands.Endoscopy.SU21.GammaInduction`.
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin use it in the proof of
Proposition 2.7.4 of *Local intertwining relations and co-tempered A-packets of
classical groups* (arXiv:2410.13504v3, §2.7, printed p. 62); see
`GammaInduction.md`. For a quadratic extension $E/F$ of $p$-adic fields with
sign $\eta$, self-dual pairs $(\psi,dx)$ on $F$ and $(\psi\circ\operatorname{Tr},dz)$
on $E$, and every unitary character $\xi$ of $F^\times$, it asserts
$$\lambda\,\gamma_E(t,\xi\circ N,\psi_E)=\gamma_F(t,\xi,\psi)\,\gamma_F(t,\xi\eta,\psi),
\qquad\lambda=\epsilon_F(1/2,\eta,\psi).$$
The identity is required for $0<\Re t<1$ and on a punctured neighbourhood of
every $t\in\mathbf C$. No unramifiedness and no condition on the residue
characteristic is assumed. Here $\gamma$ is `TateRecovery.tateGamma`:
$\gamma(s,\chi,\psi)=\epsilon(s,\chi,\psi)L(1-s,\chi^{-1})/L(s,\chi)$ with
Tate's local factors `LocalFactor.PadicAbelian.lFactor` and
`LocalFactor.PadicAbelian.epsilon`, and $\lambda$ is `quadraticLambda`.

The identity is the quadratic case of the inductivity in degree zero of local
gamma factors. The Lean proof compares Tate's local functional equations on
$E$ and on $F$ (`TateRecovery.tateStrip`) for test functions pulled back along
the norm. It uses the modules `NormPushforward`, `NormGauss`, `NormFourier` and
`GammaInductionStrip` of `Langlands.Endoscopy.SU21`, described in their own
Markdown pages.

## Auxiliary results in this module

Namespace `Langlands.Endoscopy.SU21.NormInduction`:

- `tateGamma_half_of_inv_eq`: if $\chi^{-1}=\chi$ and $\gamma(1/2,\chi,\psi)\neq0$,
  then $\gamma(1/2,\chi,\psi)=\epsilon(1/2,\chi,\psi)$. Indeed
  $\gamma(1/2)=\epsilon(1/2)L(1/2,\chi)/L(1/2,\chi)$, and the denominator is
  nonzero because the quotient is.
- `epsilon_one_half_trivial`: $\epsilon(1/2,1,\psi)=1$ for a self-dual measure.
  The trivial character has conductor $0$. Write $n$ for the conductor of
  $\psi$. The unramified formula gives
  $\epsilon(s,1,\psi)=q^{n(1-s)}\operatorname{vol}(\mathcal O)$, and
  $\operatorname{vol}(\mathcal O)=q^{-n/2}$ for the self-dual measure
  (`Langlands.Global.Hecke.selfDualHaar_integerRing`).
- `tateGamma_one_half_trivial`: $\gamma(1/2,1,\psi)=1$ for a self-dual measure.
  This follows from the two previous items, with nonvanishing from
  `TateRecovery.tateStrip`.
- `meromorphicOn_tateGamma`: $s\mapsto\gamma(s,\chi,\psi)$ is meromorphic on
  $\mathbf C$. The epsilon factor is entire
  (`LocalFactor.PadicAbelian.epsilonAt_differentiable`). The $L$-factor is $1$
  or $(1-\chi(\varpi)q^{-s})^{-1}$, and so is meromorphic in $s$ and in $1-s$.

## Proof of `gammaInduction`

1. *The strip, up to a constant.* `strip_relation` gives a constant $c$. Write
   $u=\gamma_F(s,\xi)$ and $v=\gamma_F(s,\xi\eta)$, and fix $a\in F^\times$
   with $\eta(a)=-1$; it exists since $\eta\neq1$. For every unitary $\xi$, every
   $s$ in the strip and every $t\neq0$, `strip_relation` gives
   $\gamma_E(v+\tilde\eta(-t)u)=c\,\eta(-1)uv(v+\tilde\eta(-t)u)$. At $t=-1$ and
   $t=-a$ this reads
   $$\gamma_E(v\pm u)=c\,\eta(-1)\,uv\,(v\pm u).$$
   Since $v\neq0$ (`TateRecovery.tateStrip`), $v+u$ and $v-u$ do not both
   vanish. Cancelling gives $\gamma_E=c\,\eta(-1)\,uv$.
2. *The constant.* Take $\xi=1$ and $s=1/2$. Then $\xi\circ N$ is trivial, and
   $\gamma_E(1/2,1)=\gamma_F(1/2,1)=1$ by `tateGamma_one_half_trivial`. Also
   $\gamma_F(1/2,\eta)=\epsilon_F(1/2,\eta,\psi)=\lambda$ by
   `tateGamma_half_of_inv_eq`, because $\eta^{-1}=\eta$. Step 1 gives
   $c\,\eta(-1)\,\lambda=1$.
3. *The strip.* Multiplying step 1 by $\lambda$ gives
   $\lambda\gamma_E(s)=uv$ for $0<\Re s<1$.
4. *Punctured neighbourhoods.* Let
   $D(s)=\lambda\gamma_E(s)-\gamma_F(s,\xi)\gamma_F(s,\xi\eta)$. It is
   meromorphic on $\mathbf C$ by `meromorphicOn_tateGamma`. It vanishes on the
   open strip, hence on a neighbourhood of $1/2$, so its meromorphic order at
   $1/2$ is $\top$. Since $\mathbf C$ is connected, the order is $\top$ at every
   point (`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`). So $D$
   vanishes on a punctured neighbourhood of every $t$
   (`meromorphicOrderAt_eq_top_iff`), which is the second assertion.
