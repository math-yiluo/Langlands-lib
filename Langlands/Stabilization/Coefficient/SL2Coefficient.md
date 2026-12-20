# The global coefficient for SL₂ and a quadratic torus

Let $E/F$ be any quadratic extension inside an algebraic closure of a number
field. Write $G=\mathrm{SL}_2$, $H=\mathrm{Res}^1_{E/F}\mathbb G_m$.
Use the [adjoint matrix datum and coordinates](SL2Centres.md) over
$\Gamma_F$ with trivial twist and trivial character. `SL2CoefficientStatement`
requires existence of these global coordinates and gives the calculation
for **every** such realization.

## The two divisors

Labesse and Langlands, §5, printed p. 756, give the contribution of the
nontrivial character for the regular terms of (5.2). For one torus per
quadratic extension the summand (5.9) is
\[
 \operatorname{meas}(H(F)\backslash H(\mathbb A))
 \sum_{\gamma\in H(F)}'\Phi^{H/\kappa}(\gamma,f).
\]
The multiplier immediately before (5.9) is $1/4$. `labesseLanglandsFactor`
records it as $2^{-1}2^{-1}$. One divisor accounts for the two representatives
in the torus of a regular stable class, the other for the index
$[\mathfrak E(H/\mathbb A):\mathfrak E(H/F)]$. The prime retains regular
elements. The comparison concerns the scalar multiplying the expression
including its torus volume. It makes no assertion about transfer of functions.

## Dual formulas

Use [Global](Global.md) and put $c(B)=|\pi_0(B)|$, $A=\mathrm{Aut}_{\widehat G}(H)$,
$U=Z(\widehat G)^\Gamma$, $V=Z(\widehat H)^\Gamma$.
The dual centre of $G$ is trivial and $V=\{1,t(-1)\}$. Both localization
kernels in continuous Galois cohomology have order one by cyclic action.
The relative Tamagawa factors are thus $1$ and $2$. In the conventions of
the cited pages the target values are

- $\tau_1(G)\tau_1(H)^{-1}|\mathrm{Out}|^{-1}=1/4$ (Kottwitz §9.4 p. 393).
- $j^{-1}c(A/\widehat H)^{-1} k\delta=1/4$ (Mœglin–Waldspurger VI.6.2
  p. 706). Here `autComponentOrder` is $c(A/\widehat H)=2$,
  $j=k=1$ and $\delta=c(U)c(V)^{-1}c(U^0\cap Z(\widehat H))=1/2$.
- $c(\kappa_G)^{-1} k[V:U\cap V]^{-1}|\mathrm{Out}|^{-1}=1/4$
  (Arthur (3.2.2), (3.2.4), pp. 133, 135–136). The moving space has
  dimension zero, $\kappa_G=1$ and $|\mathrm{Out}|=2$.
- $a_G|\mathrm{Out}|^{-1}\tau_1(H)^{-1}=1/4$
  (Kottwitz–Shelstad §7.4 p. 115), with $a_G=1$ in the untwisted case.

The statement includes all four rational values and the equality of the
ordinary Kottwitz expression with `labesseLanglandsFactor`.

## Sources

- `labesse-langlands-1979-l-indistinguishability-sl2`, §5, printed p. 756, nontrivial character and factor preceding (5.9), SHA-256
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`.

- `kottwitz-1986-elliptic-singular-terms`, §9.4, printed p. 393, SHA-256
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.

- `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.6.2, printed p. 706, first two displays, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

- `arthur-2013-endoscopic-classification`, §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, §7.4, printed p. 115, coefficient before (7.4.4), SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
