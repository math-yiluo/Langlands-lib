# The ordinary Tate gamma factor on the unitary strip

`Langlands.Endoscopy.TateRecovery.tateStrip` proves
[`TateStripStatement F T`](TateStrip.md) for every finite extension $F$ of
$\mathbb Q_p$ with the supplied topological data $T$. For a unitary $\chi$,
a unitary additive character $\psi$ and its self-dual Haar measure $\mu$,
the two zeta integrals converge absolutely when $0<\Re s<1$, and

$$
 Z(1-s,\chi^{-1},\widehat\varphi)
 = \gamma(s,\chi,\psi)\,Z(s,\chi,\varphi),\qquad
 \gamma(s,\chi,\psi)=\varepsilon(s,\chi,\psi,\mu)
 \frac{L(1-s,\chi^{-1})}{L(s,\chi)}\ne 0.
$$

The Fourier kernel is $\psi(xy)$. The additive form of the zeta integral
includes the density $|x|^{-1}$ of $d^\times x$ with respect to $d\mu(x)$.

## Proof

Write $q$ for the residue cardinality and $\pi$ for `uniformizerUnit T`.
Both $\chi(\pi)$ and $\chi^{-1}(\pi)$ have norm one. The two inequalities
in `ConvergesAt` therefore reduce to

$$
 e^{-\Re(s)\log q}<1,\qquad e^{-(1-\Re(s))\log q}<1.
$$

They follow from the strip bounds and $q>1$. Applying
`regularPoint_of_convergesAt` twice gives `GammaRegularAt T χ s`.
At this point `gammaValue_formula` identifies `tateGamma` with the
[regular value](../LocalFactor/Abelian/Gamma.md). Its L-ratio is a unit,
so `gammaValue_ne_zero_iff_epsilon` reduces nonvanishing to
[`epsilon_ne_zero`](../LocalFactor/RankOneStabilityCoset.md) for the given measure.

For each Schwartz–Bruhat function $\varphi$, `zeta_integrable` gives the
first integrability assertion. By `scalarFourierClosure` and self-duality,
$\widehat\varphi$ is again a Schwartz–Bruhat function, so the same theorem
applies to the reflected integral.

Finally, [`fe_strip`](../LocalFactor/Abelian/TateFunctionalEquation.md)
uses the conductor of $\chi$ for both Euler factors. The identities
`conductorAt_inv` and `conductorAt_iff` show that this also gives the
actual conductor of $\chi^{-1}$. Thus the normalized equation reads

$$
 \frac{Z(1-s,\chi^{-1},\widehat\varphi)}{L(1-s,\chi^{-1})}
 = \varepsilon(s,\chi,\psi,\mu)\, Z(s,\chi,\varphi)\,L(s,\chi)^{-1}.
$$

By `lFactorAt_ne_zero_of_regular`, the reflected L-value is nonzero.
Multiplying by it and rearranging gives the asserted equation for the
convergent integrals.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
printed pp. 55–56, (FE). Nonvanishing justifies the division by gamma on
this strip in the proof of Proposition 2.7.3, pp. 58–59.
The registered PDF `agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
