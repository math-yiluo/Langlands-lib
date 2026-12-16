# The p-adic Tate integral in additive measure

`Langlands.Endoscopy.TateRecovery.padicZeta` proves
[`PadicZetaStatement`](TateRecoveryStatement.md). Fix a finite extension
$F$ of $\mathbb Q_p$ with the supplied local-field data $T$ and an additive
Haar measure $\mu$. For any $f : F \to \mathbb C$, continuous quasicharacter
$\chi$ and $s \in \mathbb C$, the two integrals

$$
\int_{F^\times} f(x)\chi(x)|x|^s\,\frac{d\mu(x)}{|x|}
\quad\text{and}\quad
\int_F g(x)\,d\mu(x),\qquad
 g(x)=\begin{cases}
 f(x)\chi(x)\exp((s-1)\log |x|) & x\ne 0,\\
 0 & x=0
 \end{cases}
$$

have equivalent integrability conditions and equal raw Bochner values.
The second integral is
[`LocalFactor.PadicAbelian.zeta`](../LocalFactor/Abelian/Padic.md).
Equality includes the case in which both integrands fail to be integrable
and Lean assigns both integrals the value zero.

The [multiplicative convention](TateRecovery.md) comes from Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 55–56, the definition of $Z$ and the measure immediately before
Lemma 2.7.1. The registered PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The paper takes a Schwartz–Bruhat function, a unitary character and a
self-dual additive measure. The comparison here follows from the measure
formula alone. It imposes none of those restrictions and gives no region
of absolute convergence.

## Passing the density into the integrand

`tateIntegral_to_additive` proves the comparison over any nonarchimedean
local field $K$ with the Borel structures on $K$ and $K^\times$. It takes
any $g$ vanishing at zero whose restriction to the units is
`tateIntegrand f χ (s - 1)`. Let $i : K^\times \hookrightarrow K$ be the
inclusion. The measure `multiplicativeMeasure μ` weights the pullback of
$\mu$ along $i$ by $d(x)=|x|^{-1}$. This density is finite and measurable
by `Plancherel.continuous_residueNormalizedAbsoluteValue` and continuity
of $i$. For each unit, $|x|>0$, so `Complex.exp_sub` and `Real.exp_log` give

$$
 |x|^{-1}\exp(s\log |x|)=\exp((s-1)\log |x|).
$$

Thus multiplying the original integrand by the density gives $g\circ i$.
Mathlib's `integrable_withDensity_iff_integrable_smul'` and
`integral_withDensity_eq_integral_toReal_smul` implement this step for
integrability and the integral respectively.

The inclusion is an open embedding, hence a measurable embedding. Its
`integrable_map_iff` and `integral_map` lemmas apply even when measurability
of $g$ is unknown. By `map_comap`, pushing the pullback forward gives
$\mu$ restricted to the image of $i$. Every nonzero field element lies
in this image. Since $g(0)=0$, removing the restriction preserves both
integrability and the integral.

Finally `padicZeta` takes $g$ to be `LocalFactor.PadicAbelian.zetaIntegrand T f χ s`.
Its zero branch supplies $g(0)=0$. On units, `characterExtension` evaluates
to $\chi$ and
[`T.residueNormalizedAbsoluteValue_eq_normalizedAbs`](../LocalField/PadicResidueNormalization.md)
identifies the absolute values, so the restriction is the required integrand.
