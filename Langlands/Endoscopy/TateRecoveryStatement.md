# Fourier recovery of the weighted transform

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (AGIKMS), *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§2.7, printed pp. 55–56, Lemma 2.7.1 and its proof. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The five propositions in `Langlands.Endoscopy.TateRecovery` use the
[positive Fourier transform and measures](TateRecovery.md). This module
states them without proofs. The main assertions cover the nonarchimedean
case, including the characteristic-zero fields of the classification.
They allow arbitrary characteristic since the support and inversion argument
uses only the local-field structure. All measurable spaces in use carry their
Borel structures. `TotallyDisconnectedSpace F` is explicit for `IsSelfDual`.
It follows from the local-field assumptions by
`Langlands.LocalFieldTopology.totallyDisconnectedSpace`.

## Lemma 2.7.1

`RecoveryStatement F ψ μ φ χ s a` takes a nontrivial continuous unitary additive
character $\psi$, an additive Haar measure $\mu$, a Schwartz–Bruhat function
$\varphi$, a continuous quasicharacter $\chi$, any $s\in\mathbb C$ and
$a\in F^\times$. It requires self-duality for $\psi$, $|\chi(x)|=1$ at every
unit of the field, and compact Fourier support disjoint from zero. It asserts
absolute convergence of the inner integral for each $b$, absolute convergence
of the outer integral, and the two equalities

$$
\int_F Z(1-s,\chi^{-1},\widehat{\varphi_b})\psi(ab)\,d\mu(b)
=\Phi(a)=\widehat\varphi(a)\chi(a)^{-1}|a|^{-s}.
$$

Neither the functional equation printed above the lemma nor analytic
continuation enters the hypotheses. The two integrability assertions concern
iterated integrals. They make no claim of absolute integrability on a product.

## Steps in the source argument

* `TranslationStatement` uses an arbitrary additive Haar measure. It asserts
  that $\varphi_b$ is a test function, that its Fourier integrands are integrable
  and that $\widehat{\varphi_b}(x)=\widehat\varphi(x)\psi(-bx)$. The sign comes
  from replacing $y$ by $y+b$ as integration variable.
* `ZetaFourierStatement` has the hypotheses of recovery before choosing $a$.
  It asserts that $\Phi$ is an integrable test function supported away from
  zero. For each $b$, $\widehat{\varphi_b}$ is also a test function supported
  away from zero. The Tate integrand and the additive Fourier integrand at
  $-b$ are integrable for their respective measures, and
  $Z(1-s,\chi^{-1},\widehat{\varphi_b})=\widehat\Phi(-b)$. The function of
  $b$ on the left is required to be Schwartz–Bruhat, a consequence of this
  identification and Fourier closure. The density reduces the exponent
  $1-s$ to $-s$. Replacing $b$ by $-b$ in the outer integral then gives
  $\widehat{\widehat\Phi}(-a)$, which is $\Phi(a)$ by `IsSelfDual`.

## Measure and Library comparisons

These are auxiliary formulations of the convention at the top of p. 56.
`MultiplicativeHaarStatement` asserts that the specified $d\mu(x)/|x|$
is Haar on $F^\times$ for any additive Haar measure. The scaling of additive
Haar by $|x|$ is canceled by the reciprocal density.

`PadicZetaStatement` specializes to a finite extension of $\mathbb Q_p$ with
its supplied local-field structure (written `T : F.TopologicalData`
in Lean). For arbitrary $f$, $\chi$ and $s$ it equates the raw integral on
$F^\times$ with `LocalFactor.PadicAbelian.zeta T μ.measure f χ s` and asserts
equivalence of integrability. In the latter expression the integrand is zero
at zero and $f(x)\chi(x)\exp((s-1)\log|x|)$ elsewhere, against additive Haar.
`T.residueNormalizedAbsoluteValue_eq_normalizedAbs` identifies the two absolute
values. This comparison alone makes no convergence assertion for arbitrary $f$.
The [example](TateRecoveryExample.md) applies it at $1-s$ with $\chi^{-1}$.
