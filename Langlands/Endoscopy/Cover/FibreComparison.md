# Prime comparison at the torus point of an admissible embedding

`FibreComparisonStatement` addresses the quasi-split calculation in Kaletha,
*Covers of reductive groups and functoriality*, (4.3.1)–(4.3.3), Proposition
4.5.1 and Remark 4.5.2, pp. 63, 65–68. Use the inverse endoscopic datum $D'$
for the classical product. The image $t$ of the torus point is required to
map to $\gamma_G$ itself, as in the choice of $\varphi_{\gamma,\delta}$
on p. 66. Use the regularity and isomorphism hypotheses of
`ChoicePinningStatement`.

The theorem states that the image of $s_T$ is $s^{-1}$, that
$\Delta_{III_1}=1$, and that a classical third-factor cocycle $a$ realizes
$\Delta_{III_2}$ by the ordinary character $\eta_3$ obtained from the given
torus pairing. It supplies a root extension $E$, χ-character $\theta$ and
pinning function $P$ with their specified representative formulas.
The classical value $\Delta$ is `pinnedWithoutIV` for $D'$. Thus no Weyl
discriminant occurs.

`PrimeFibreLaw` specifies the remaining **conditional** comparison. Use a
root extension model $R$ identified with $E$ by $e$, a cover $C$ and an
auxiliary extension $X$ of the same torus. Let $I$ be the relative character
and $\nu$ an auxiliary twist. Assume `IsToralComparison` for the characters
$\theta\circ e$, $(\eta_3\circ\pi_X)\nu$, $I$ and $\mu_1$. For every
compatible pair $(b,y)$ above $t$ the conclusion is
$$
\Delta\nu(y)=\Delta'_x(b)\mu_1(b,y),\qquad
\Delta'_x(b)=P(e(r))^{-1} I(r,b)
$$
for any root lift $r$ above $t$. The cover factor is anti-genuine. The
product is independent of $b$ for fixed $y$. On translating $y$ by $z$ in
the kernel of $X$ it changes by $\lambda_1(z)^{-1}$ in the Kottwitz–Shelstad
convention. This statement treats a single torus fibre. It requires the
toral comparison and does not construct the global comparing character
or identify an arbitrary auxiliary twist with one from a z-pair.

The local duality module supplies `TorusDualityStatement`. The classical
transfer-factor modules supply `DeltaIIIOneValueEqStatement`,
`Weil.ChoiceCentralizerLeTorusStatement`, `ConjugatingIsoMaximalTorusStatement`
and `Weil.DeltaIADataChangeStatement`. The remaining premises are the root
and pinning statements in `Cover`. These inputs relate the neutral stable
conjugacy class and the genuine root evaluation to the four classical terms.
