# Proposition II.3.2

Proposition II.3.2 of *Metaplectic forms* (pp. 132–133) relates the Dirichlet series of Gauss sums at \(S=S(\mathfrak A)\) to two series at \(S'=S\cup\{v\}\), where \(v\) is the place of a prime \(\mathfrak p\) coprime to \(\mathfrak A\). `KPRankTwoGaussPrimeReductionStatement` states this identity.

## Source setting

The statement quantifies over the setting of pp. 128–129. \(K\) is totally imaginary, \(n\) is positive and `hζ` is a primitive \(n\)-th root of unity in \(K\). Every finite place outside \(S\) lies in `kpNumberFieldTamePlaces n`, and the ring of \(S\)-integers is principal (assumption (A)). The character \(\varepsilon\) of \(\mu_n(K)\) is injective, as the proposition requires. The additive character \(\psi\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`, the conditions on \(e_0\). On p. 128 the source also requires \(1+\mathfrak A\mathcal O_v\subseteq(K_v^\times)^n\) at every \(v\in S\), for the ideal \(\mathfrak A\) with support \(S\). That condition serves the test sections of p. 129, not the Gauss sums, and the statement does not involve \(\mathfrak A\). It imposes nothing on \(S\): by Hensel's lemma, a sufficiently high power of the product of the primes of \(S\) satisfies it.

## The hypotheses of the proposition

The place \(v\) is outside \(S\), and \(\pi\in R\) has principal divisor \(v\) outside \(S\), so \(\pi R=\mathfrak pR\). For nonzero \(X\in R\) put \(\ell=\operatorname{ord}_v(X)\) and \(X_0=X\pi^{-\ell}\). The two arithmetic hypotheses are those of the source:

1. \(\pi^{\ell+1}\) is an \(n\)-th power at the places of \(S\) and at infinity;
2. the natural map from \(U_n(\mathfrak A)\) to \(\mathcal O_v^\times/(\mathcal O_v^\times)^n\) is surjective.

The quasicharacter \(\varphi'\) at \(S'\) is a `KPGaussSeriesCharacter K S' n`, so it is trivial on \(U_n(\mathfrak A\mathfrak p)\). The source asks that \(\varphi'\) agree with \(\varphi\) on the old factors and be unramified at \(v\). The statement encodes this by a Hecke character \(\chi\) that is a Hecke extension of both \(\varphi\) and \(\varphi'\). Agreement on the old factors follows because \(\chi\) restricts there to the pullback of both characters by the \(n\)-th power maps. Unramifiedness at \(v\) follows because \(\chi\) is unramified outside \(S\). Conversely, let \(\varphi'\) satisfy the source conditions and let \(\chi\) be the Hecke extension of \(\varphi\). Since \(\pi\) is an \(S'\)-unit, \(\pi^n\) lies in \(U_n(\mathfrak A\mathfrak p)\), so \(\varphi'_v(\pi^n)=\varphi(\pi^n)^{-1}\). Triviality of \(\chi\) on the principal idele \(\pi\) gives \(\chi_v(\pi)=\varphi(\pi^n)^{-1}\) as well, so \(\chi\) is also the Hecke extension of \(\varphi'\). The common Hecke extension gives the three series the same finite \(L\)-factor.

## The identity

Write \(q=N(v)\) and \(z=\varphi(\pi^n)\). The source identity is

\[
\psi_{\mathfrak A}^{0}(\varphi,\varepsilon_1,X)=c_\ell(z)\,\psi_{\mathfrak A\mathfrak p}^{0}(\varphi',\varepsilon_1,X_0\pi^{\ell})+g_{\mathfrak A}(\varepsilon_1^{\ell+1},X_0,\pi)\,q^{\ell}\,\varphi(\pi^{\ell+1})\,\psi_{\mathfrak A\mathfrak p}^{0}(\varphi',\varepsilon_1,X_0\pi^{n-\ell-2}),
\]

where \(c_\ell(z)\) is the quotient on p. 132. `kpGaussPrimeReductionCoefficient q n ℓ z` is \(\sum_{j=0}^{\lfloor\ell/n\rfloor}\Phi(v^{nj})z^j\), with \(\Phi(v^0)=1\) and \(\Phi(v^k)=q^k-q^{k-1}\) for \(k>0\). This is the finite sum on p. 133. With \(y=q^nz\) it equals the quotient \(\bigl(1-q^{n-1}z-(1-q^{-1})y^{1+\lfloor\ell/n\rfloor}\bigr)/(1-y)\) of p. 132 wherever \(y\ne1\), and it is the polynomial value at the removable point \(y=1\).

Each series is the evaluation `kpGaussDirichletSeries` on supplied representative families, with the common Hecke extension. The statement gives the numerators \(X=X_0\pi^\ell\) and \(X_0\pi^{n-\ell-2}\) as \(S'\)-integers. It asserts the identity for every choice of the representative families of the three series and of the representatives for the prime Gauss sum \(g_{\mathfrak A}(\varepsilon_1^{\ell+1},X_0,\pi)\). It assumes \(\sigma(\varphi)>3/2\), the half-plane of absolute convergence recorded on p. 132 and stated in `KPRankTwoGaussDirichletConvergenceStatement`. The source proof rearranges the absolutely convergent series there.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3: the setting, assumption (A) and \(e_0\) on pp. 128–129; the series and its Hecke character on p. 131; Proposition II.3.2 and its proof on pp. 132–133 (PDF pp. 99–100). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
