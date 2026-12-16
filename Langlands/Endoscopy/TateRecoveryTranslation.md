# Fourier transform of a translate in Tate recovery

`Langlands.Endoscopy.TateRecovery.translation` proves
[`TranslationStatement`](TateRecoveryStatement.md). Let $F$ be a nonarchimedean
local field, $\psi$ a continuous nontrivial unitary additive character, and $\mu$
any additive Haar measure as in [HarmonicAnalysis.Basic](../HarmonicAnalysis/Basic.md).
For a Schwartz–Bruhat function $\varphi$ and $b\in F$, put
$\varphi_b(y)=\varphi(y+b)$. With the positive Fourier kernel, for every $x\in F$,

$$
\widehat{\varphi_b}(x)
=\int_F \psi(yx)\varphi(y+b)\,d\mu(y)
=\widehat\varphi(x)\psi(-bx).
$$

This is the translation identity used in the proof of Lemma 2.7.1 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 55–56 (registered PDF `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The source takes self-dual measure and assumes Fourier support away from zero
for recovery. The translation identity holds for every Schwartz–Bruhat input
and is independent of the normalization of Haar measure.

## Proof

The map $y\mapsto y+b$ is the homeomorphism `Homeomorph.addRight b`.
Precomposition preserves local constancy by continuity and compact support
because the inverse homeomorphism sends the support to a compact set. This
proves `translate φ b ∈ schwartzBruhatSubmodule F`. Applying
`fourierIntegrand_integrable` to the resulting test function proves absolute
convergence for each $x$. Indeed the product with the continuous character is
continuous and supported on a compact set, which has finite Haar measure.

Now `integral_add_right_eq_self` at $-b$ replaces $y$ by $t-b$. The test
function becomes $\varphi(t)$, and `ψ.complex.map_add_eq_mul` gives

$$
\psi((t-b)x)\varphi(t)=\psi(tx)\varphi(t)\psi((-b)x).
$$

This pointwise equality gives equality of the integrals by `integral_congr_ae`.
Pulling the last factor out by `integral_mul_const` leaves the defining integral
of `fourierTransform ψ μ φ x`.
