# Meromorphic continuation of the rank-two Gauss sum series

After Theorem II.3.3, on p. 134 of *Metaplectic forms*, Kazhdan and Patterson conclude the following for injective \(\varepsilon\). The series \(\psi_{\mathfrak A}^{0}(\varphi,\varepsilon,X)\) has an analytic continuation to the group of all \(\varphi\), with at most a simple pole in \(\sigma(\varphi)>1\), located at a single character \(\varphi_0\). `KPRankTwoGaussDirichletContinuationStatement` states this continuation along each complex line of norm twists of \(\varphi\).

## Source setting

The statement quantifies over the setting of pp. 128–129. \(K\) is totally imaginary, \(n\) is positive and `hζ` is a primitive \(n\)-th root of unity in \(K\). Every finite place outside \(S\) lies in `kpNumberFieldTamePlaces n`, and the ring of \(S\)-integers is principal (assumption (A)). The character \(\varepsilon\) is injective. The additive character \(\psi\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`, the conditions on \(e_0\). On p. 128 the source also requires \(1+\mathfrak A\mathcal O_v\subseteq(K_v^\times)^n\) at every \(v\in S\), for the ideal \(\mathfrak A\) with support \(S\). That condition serves the test sections of p. 129, not the Gauss sums, and the statement does not involve \(\mathfrak A\). It imposes nothing on \(S\): by Hensel's lemma, a sufficiently high power of the product of the primes of \(S\) satisfies it. Finally \(X\) is a nonzero \(S\)-integer and \(\sigma=\sigma(\varphi)\) is the exponent of `KPGaussSeriesCharacter.HasAbsoluteExponent`.

## The twisted series

`kpGaussLocalNormTwist a s` is \(|a|^{-s}\), where \(|a|\) is `kpGaussLocalAbsoluteValue a`, the product of the normalized absolute values at \(S\) and at infinity. The line through \(\varphi\) consists of the characters \(\varphi_s\colon a\mapsto\varphi(a)|a|^{-s}\) for \(s\in\mathbf C\), and \(\sigma(\varphi_s)=\sigma+\operatorname{Re}s\). The Hecke extension of \(\varphi_s\) is \(\chi|\cdot|_{\mathbf A}^{-ns}\), where \(\chi\) is the Hecke extension of \(\varphi\), because it restricts to the pullback of \(\varphi_s\) by the \(n\)-th power maps. The factor \(L_f(1-n,(\chi|\cdot|_{\mathbf A}^{-ns})^{-1})\) of `kpGaussDirichletSeries` for \(\varphi_s\) is therefore \(L_f(1-n+ns,\chi^{-1})\).

`kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s` is an evaluation on supplied data, like `kpGaussDirichletSeries`. It multiplies each term `kpGaussDirichletTerm` by the twist at the selected modulus of its class. It then sums over the classes with Lean's unconditional sum and multiplies by `kpGaussFiniteHeckeLFunction χ⁻¹ (1 - n + n s)`, the factor \(L_f(1-n+ns,\chi^{-1})\). At \(s=0\) its value is that of `kpGaussDirichletSeries`. The continuation on p. 134 is deduced from Theorem II.3.3, and the proof of that theorem on pp. 139–140 normalizes the series by this factor. The factor printed with the definition on p. 131 would give \(L_f(1-ns,\chi)\) instead; the page of `kpGaussDirichletSeries` compares the two at each finite place. Granting `KPRankTwoGaussSumWellDefinedStatement`, in the setting above each twisted term is the source term \(g_{\mathfrak A}(\varepsilon,X,c)\varphi_s(c)\) of the series for \(\varphi_s\). Granting `KPRankTwoGaussDirichletConvergenceStatement`, the twisted terms are summable when \(\sigma+\operatorname{Re}s>3/2\).

## The assertion

For every representative family \(T\) and the Hecke extension \(\chi\) of \(\varphi\), the statement asserts a function \(F\colon\mathbf C\to\mathbf C\) such that:

- \(F\) is meromorphic in normal form on \(\mathbf C\);
- \(F(s)\) equals the twisted series wherever \(\sigma+\operatorname{Re}s>3/2\);
- where \(\sigma+\operatorname{Re}s>1\), the order of \(F\) at \(s\) is at least \(-1\);
- if that order is negative, then \(\varphi_s(a)=|a|^{-(1+1/n)}\) for every \(a\).

The source continues in the full group of quasicharacters. The statement restricts this continuation to the complex line of norm twists through each quasicharacter. It asserts nothing about the dependence on \(\varphi\) in directions transverse to these lines.

## The pole character

With the convention \(|\varphi(a)|=|a|^{-\sigma(\varphi)}\) of p. 132, the character \(a\mapsto|a|^{-(1+1/n)}\) has \(\sigma=1+1/n>1\). This exponent is also what gives the factor \(N(\pi)^{-1-(\ell+1)/n}\) in the residue recurrence on p. 134. There the factor \(\varphi(\pi^{\ell+1})\) of Proposition II.3.2, evaluated at the pole character, is multiplied by \(N(\pi)^\ell\). The pole character displayed on p. 134, \(\prod_w|x_w|_w^{1+1/n}\), has \(\sigma=-(1+1/n)\) and lies outside the region \(\sigma>1\). It therefore has a sign error under that convention, and the statement uses the exponent \(-(1+1/n)\).

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3: the setting, assumption (A) and \(e_0\) on pp. 128–129; the series and its Hecke character on p. 131; the exponent on p. 132; the continuation, the pole and the residue recurrence after Theorem II.3.3 on p. 134 (PDF p. 101); the finite \(L\)-factor in the proof of Theorem II.3.3 on pp. 139–140 (PDF pp. 106–107). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
