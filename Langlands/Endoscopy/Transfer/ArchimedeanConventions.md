# Archimedean change of factor convention

`Langlands.Endoscopy.Transfer.Archimedean.ConventionsStatement` compares the matching equations of [ArchimedeanMatching](ArchimedeanMatching.md) for the two pairings. The comparison keeps the transported measures fixed and uses smooth tests on both Lie groups, with compact support modulo the auxiliary kernel on the target. All smoothness is over $\mathbb R$.

## Coefficients and characters

Use the `FactorTerms` of [Conventions](Conventions.md), with three supplied terms on related pairs. By Kottwitz–Shelstad, *On splitting invariants and sign conventions in endoscopic transfer*, §§5.3–5.4, (5.3.1) and (5.4.1), the two products without the discriminant are

$$
 b'=(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II},\qquad
 b_D=\Delta_I^{\rm new}\Delta_{II}^{-1}\Delta_{III}.
$$

For a nonzero scalar $e$, `scaled` multiplies either product by $e$ on the related locus. `coefficient` uses that scaled product in `rawFactor`. Write $b_0$ for the extension of $b$ by zero. With $A(p),B(\delta)$ the two roots of [ArchimedeanMatching](ArchimedeanMatching.md), the coefficient is

$$
 C_e(b;\delta,p)=e\, b_0(\delta,p) A(p)/B(\delta).
$$

The statement asserts that multiplying this coefficient by $\sqrt d$, where $d=|N.\mathrm{det}|_F$, gives the coefficient with the full source root $\sqrt{|D_\alpha(p)|_F}$ in place of $A(p)$. This separates the determinant omitted in Shelstad, *On geometric transfer in real twisted endoscopy*, §5, pp. 1936–1938, from the transported measures of §11, pp. 1977–1978.

`MatchesPrime` takes $b'$ and characters $\omega,\chi$. `MatchesD` takes $b_D$ and the inverse characters, as in Kottwitz–Shelstad §4.3 and pp. 13–14. The statement gives $b_D=(b')^{-1}$, equivalence of the `FactorLaw` predicates with this change of characters and

$$
 C_e(b_D;\delta,p)=(b'_0(\delta,p))^{-2} C_e(b';\delta,p).
$$

This includes unrelated pairs by the zero convention for inversion in Lean. In each convention, matching for $(f,g)$ with scalar one is equivalent to matching for $(f,eg)$ with scalar $e$. For Whittaker normalization in the quasi-split case with a preserved splitting, both (5.5.1) and (5.5.2) take the supplied $e=\varepsilon_L(V,\psi)$.

## Changing the tests

For smooth nowhere vanishing $a$ on $G(F)$ and $v$ on $J(F)$, `CompatibleWeights` requires

$$
\begin{aligned}
 a(x^{-1}p\alpha(x))&=|\omega(x)|^2a(p) && (p\text{ regular}),\\
 v(cy)&=|\chi(c)|^2v(y),\\
 v(y)&=v(\delta) &&(y\text{ geometrically conjugate to regular }\delta),\\
 a(p)&=v(\delta)|b'(\delta,p)|^2 &&((\delta,p)\text{ related}).
\end{aligned}
$$

The statement gives constant weights one for unitary $\omega,\chi,b'$. With any compatible weights it gives bijections of the two test spaces by

$$
 f_D(x)=a(x)\overline{f(x)},\qquad
 g_D(y)=\frac{e}{\bar e}\,v(y)\overline{g(y)}.
$$

These take prime matching to renormalized matching in both directions and give equivalence of the assertions that every source test admits a match. The weights compensate for the difference between inverse and complex conjugate. On a related pair, $b_D a(p)=v(\delta)\overline{b'}$, and the phase $e/\bar e$ restores the original scalar. This derived comparison is conditional on the weights and does not construct the terms or the epsilon factor.
