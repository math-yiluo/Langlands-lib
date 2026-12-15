# Recovery at one for an integral-unit test

This is a specialization of the hypotheses and conclusion of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 55–56,
Lemma 2.7.1. The registered PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The choice of the integral-unit shell is an example derived here.

For any self-dual pair $(\psi,\mu)$ as in the [statements](TateRecoveryStatement.md),
`Langlands.Endoscopy.TateRecovery.unitTest ψ μ h` constructs a nonzero
Schwartz–Bruhat function $\varphi$ with $\widehat\varphi=1_U$, where
$U=\mathcal O_F^\times$ is the sphere of multiplicative valuation one.
The sphere is clopen and closed in the compact unit ball. The construction
uses `Hecke.TestFunction.characteristic` and `scalarFourierClosure` to take
$\varphi=\widehat{1_U}$. Inversion gives $\widehat\varphi(x)=1_U(-x)=1_U(x)$,
so this choice also realizes the inverse transform. The support is exactly
$U$, which excludes zero, and the value at one of the transform rules out
$\varphi=0$.

The first Lean example takes `RecoveryStatement` for this test at $a=1$ as a
premise. For every unitary $\chi$ and every complex $s$ it simplifies the
asserted integral to $1$, since $\widehat\varphi(1)=\chi(1)=|1|=1$. The
second example takes `PadicZetaStatement` as a premise and applies it to
$\widehat{\varphi_b}$, $\chi^{-1}$ and $1-s$ for an arbitrary test on a
p-adic field. These examples check the applications of the propositions.

The final example needs neither premise. For each prime $p$ it uses
`padicUnitaryAdditiveCharacterExists` and `padicSelfDualMeasureExists` on
`PadicField.rational p`, then `unitTest`, to realize the additive character,
self-dual measure and nonzero test with Fourier support away from zero on
$\mathbb Q_p$.
