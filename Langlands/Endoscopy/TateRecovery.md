# Tate integrals for additive translates

The notation follows Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (AGIKMS),
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed pp. 55–56, through Lemma 2.7.1 and its proof.
The registered PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

In `Langlands.Endoscopy.TateRecovery` let $F$ be a nonarchimedean local field.
`HarmonicAnalysis.SchwartzBruhat F` consists of complex locally constant
functions with compact support. For such a $\varphi$, `translate φ b` is the
function $\varphi_b(y)=\varphi(y+b)$. The shared `fourierIntegral` uses

$$
\widehat f(x)=\int_F \psi(yx) f(y)\,d\mu(y).
$$

This is the positive kernel of p. 55 by commutativity. `fourierTransform` is
its restriction to Schwartz–Bruhat inputs. The additive character is a
`UnitaryAdditiveCharacter`, continuous, circle-valued and nontrivial. Its
`complex` projection appears in the integral. The regular additive Haar measure
$\mu$ has the self-dual normalization in the recovery statements.

`SupportedAway f` asks that the closure of the nonzero locus be compact and
exclude $0$. For a Schwartz–Bruhat function this expresses membership in
$C_c^\infty(F^\times)$ by extension by zero. In particular the function
vanishes on a whole neighborhood of zero.

`multiplicativeMeasure μ` first pulls $\mu$ back along the inclusion
$F^\times\hookrightarrow F$, then applies the density $|x|^{-1}$ there.
The measurable spaces in the statements are Borel. The absolute value is
`LocalField.residueNormalizedAbsoluteValue`, so a uniformizer has value
$q^{-1}$ for residue cardinality $q$. `absPower x s` uses
$\exp(s\log|x|)$ with the real logarithm and $x\in F^\times$.
`Quasicharacter F` is a continuous homomorphism $F^\times\to\mathbb C^\times$.
The unitary condition is imposed in the [statements](TateRecoveryStatement.md).

`tateIntegrand f χ s` is $f(x)\chi(x)|x|^s$. Thus `translatedZeta ψ μ φ χ s b`
uses the integral on p. 56 with both changes of argument made explicitly,

$$
Z(1-s,\chi^{-1},\widehat{\varphi_b})=
\int_{F^\times}\widehat{\varphi_b}(x)\chi(x)^{-1}|x|^{1-s}\,\frac{d\mu(x)}{|x|}.
$$

Removing the translation phase and including the density gives the function
`auxiliary ψ μ φ χ s`, written $\Phi$ on p. 56. It is zero at zero and equals
$\widehat\varphi(x)\chi(x)^{-1}|x|^{-s}$ elsewhere. The definitions use raw
Bochner integrals. Absolute convergence is part of the proposition targets.
