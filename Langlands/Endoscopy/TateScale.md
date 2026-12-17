# Changing the additive character in the rank-one Tate factor

Let $F$ be a p-adic field with topological data $T$, residue cardinality
$q$, and $a\in F^\times$. For $\psi_a(x)=\psi(ax)$ and additive Haar
measure $\mu$, `Langlands.Endoscopy.TateRecovery.scaledHaar T μ a`
constructs the measure

$$
\mu_a=|a|_F^{1/2}\mu.
$$

It uses the positive square root of the normalized absolute value on
units. `scaledHaar_measure` gives its underlying measure and
`scaledHaar_isSelfDual` proves that self-duality for $\psi$ passes to
self-duality for $\psi_a$. In the proof, multiplication by $a$ pushes
$\mu$ forward to $|a|_F^{-1}\mu$ by `padicScalarHaarScaling`.
`IsSelfDual.scale_of_map` then applies because the square of the Haar
multiplier is $|a|_F$. This establishes integrability in the second
Fourier transform as well as inversion on Schwartz–Bruhat functions.

For every continuous quasicharacter $\chi$ of $F^\times$ and every complex
$s$, `epsilon_scale` proves

$$
\varepsilon(s,\chi,\psi_a,\mu_a)=
\chi(a)|a|_F^{s-1/2}\varepsilon(s,\chi,\psi,\mu).
$$

The proof uses the actual conductor of $\chi$ and the equality
$n(\psi_a)=n(\psi)+\operatorname{ord}(a)$. At fixed measure,
`PadicAbelian.epsilonAt_mulShift` supplies $\chi(a)|a|_F^{s-1}$.
`PadicAbelian.epsilonAt_smul_measure` contributes the square root.
Taking the real logarithm of this positive root combines the powers in
the complex exponential. The residue-normalized absolute value of
[`absPower`](TateRecovery.md) agrees with the one supplied by $T$.
In particular `absPower_uniformizer` gives $|\varpi|_F^s=q^{-s}$,
expressed as `PadicAbelian.spectralVariable T s`.

`gammaValue_scale` gives the same multiplier for the direct Tate gamma
value at each `GammaRegularPoint T χ`, since the quotient of $L$-factors
is unchanged. This is the common regular domain of the two individual
$L$-values. Both scaling equalities apply to arbitrary Haar input, with
self-duality needed for the normalized Fourier interpretation.

These are derived consequences of the Library's Fourier and Gauss
integral formulas in the conventions of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 55–56
(positive Fourier kernel, self-dual measure and (FE)) and pp. 58–59
(Proposition 2.7.3). The registered PDF is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Here the scaling calculation concerns the abelian factor on the right
of that proposition. Identification with the intertwining integral
requires the rank-one comparison.
