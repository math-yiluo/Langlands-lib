# Whittaker normalization at infinite places

Use ordinary endoscopy for a quasi-split group $G$ with an L-group
presentation of the endoscopic extension as in [ArchFactors](ArchFactors.md).
Take a real or complex field $F$, separable closure $K$ and rational
splittings. The splitting and a nontrivial additive character specify the
Whittaker datum as in Kottwitz and Shelstad, *Foundations of twisted
endoscopy* (1999), §5.3, pp. 61–65. The formulas take these inputs
directly. They do not construct a quotient by conjugacy of Whittaker data.

## The common scalar

`Arch.Whittaker.AdditiveData` gives a field isomorphism to $\mathbb R$ or
$\mathbb C$ and a nonzero scale $a$ there. In these coordinates `character`
is $x\mapsto\exp(2\pi i a x)$ in the real case and
$x\mapsto\exp(2\pi i\operatorname{Tr}_{\mathbb C/\mathbb R}(a x))$ in the
complex case. The topology is understood via these coordinates. In the real
case supply the nonidentity involution $s$ of $K/F$. This is the image of
$-1$ under reciprocity. In the complex case that image is the identity.
The formulas themselves can be formed before specifying that $K$ is a
separable closure.

Use $V=V_G-V_H$ of §5.3, p. 65. The two actions in `action` complexify
the character lattices of the splitting tori as in
[WhittakerArtin](WhittakerArtin.md). `determinant` is the quotient of
the determinants of the two actions at the image of $-1$. In the real
case let $m_G,m_H$ be the dimensions of the $-1$ eigenspaces of $s$
(`signMultiplicity`). The scalar `epsilon` is
$$
 \epsilon_L(V,\psi_a)=
 \frac{(i\,\operatorname{sgn}a)^{m_G}}{(i\,\operatorname{sgn}a)^{m_H}}.
$$
Indeed each representation of the order-two group splits into trivial and
sign characters. The [archimedean block formula](../../LocalFactor/ArchimedeanScaling.md)
`RealCharacterData.coe_epsilon` at exponent zero gives $1$ and
$i\,\operatorname{sgn}a$ at the central point with self-dual measure.
The factor $|a|^{-1/2}$ cancels the measure scale $|a|^{1/2}$. Over a
complex field the Galois action is trivial and `epsilon` is one.
This is the explicit evaluation used in the definition.

## Products

`Arch.choiceDeltaI`, `choiceDeltaIIIOne` and `choiceDeltaIV` select the
sign pairings and the discriminant with local degree from `Arch.deltaZero`.
Use the same absolute value, the usual modulus in the intended application.
At strongly regular $g\in G(F)$ the following conditions on a function
$\Delta(h,g)$ apply for every admissible choice.

* `IsWhittakerNormalized` sets $\Delta_\lambda=\epsilon_L(V,\psi)\Delta_0$
  as in §5.3, p. 65.
* `IsWhittakerNormalizedD` sets $\Delta_D^\lambda=\epsilon_L(V,\psi)\Delta_{D,0}$
  when the choice with inverse $\chi$-data is admissible too.
  `deltaZeroD` changes $\Delta_0$ by using
  $\Delta_{III_2,D}=\langle\gamma,a(\chi^{-1})\rangle^{-1}$ in place of
  $\Delta_{III_2}$, using [deltaIIITwoD](Whittaker.md).
* `IsWhittakerNormalizedPrime` takes an inverse datum with the same extension
  and $s$ replaced by $s^{-1}$. It imposes `IsWhittakerNormalized` for
  this datum, so $\Delta'_\lambda=\epsilon_L(V,\psi)\Delta'_0$.

The last two conventions are Kottwitz and Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer* (2012), (5.1.1)–(5.1.2),
(5.5.1)–(5.5.2) and the standard endoscopy specialization on p. 16.
Both multiply by the same scalar. The predicates impose no value on pairs
without the indicated witnesses.
