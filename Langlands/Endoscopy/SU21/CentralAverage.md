# Intertwining a test section and integrating the center

`Langlands.Endoscopy.SU21.CentralAverageStatement F E` gives the formulas
before applying Lemma 2.7.2 in the proof of Proposition 2.7.4 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 61–62. The registered PDF is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be quadratic over characteristic-zero nonarchimedean local
fields with the module topology and Borel structures. Finite dimensionality
and separability are explicit. Take additive Haar measures $dx,dy$ on
$E,E_0$ and use $d^\times x=dx/|x|_E$ on $E^\times$. Fix unitary
characters $\chi,\mu$ on $E^\times,E^1$ and a [test section](TestSection.md)
$f$ associated to the tensor $\varphi\otimes h$. Write
$\xi=\chi\widetilde\mu^{-1}$ and $\nu(x)=\chi(x\bar x)$ (`normLift`).
For $b\in E$, put $j_b(c)=(Jf)(\widetilde w^{-1}n(b,c))$ and
$d=\chi(2)^{-1}|2|_E^{1/2-s}$. With $z=1+y$, `transformedKernel` is
$$
 K_b(c,x,y)=\varphi(x+b)\nu(x)|x|_E^{2s}\xi(z)|z|_E^{s-1}
 h\left(c-\frac{x\bar x y}{2}+\frac{x\bar b-\bar x b}{2}\right).
$$
For $\Re s>0$ the assertion requires absolute integrability in $(x,y)$
for each $b,c$ and the formula
$$
 j_b(c)=d\int_{E^\times\times E_0}K_b(c,x,y)\,d^\times x\,dy .
$$
The scalar $d$ combines the inducing multiplier at $x\bar x z/2$ with
the second [Jacobian](Jacobian.md). For $0<\Re s<1/2$ the statement also
requires joint absolute integrability in $(c,x,y)$, integrability of $j_b$
for the same line measure $dc=dy$, and
$$
 \int_{E_0}j_b(c)\,dc=d\left(\int_{E_0}h(c)\,dc\right)
 A(s,\xi) Z_E(2s,\nu,\varphi_b),\qquad \varphi_b(x)=\varphi(x+b).
$$
Here $A$ is [the skew-line integral](TraceIntegral.md), and the last
factor uses the multiplicative Haar integral of `TateRecovery.tateIntegrand`.
The identity stops before substituting the value of $A$, so arbitrary
Haar measures are permitted and no Fourier support restriction is needed.
