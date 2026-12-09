# The Dirichlet series of restricted Gauss sums

Kazhdan and Patterson define \(\psi_{\mathfrak A}^{0}(\varphi,\varepsilon_1,X)\) on p. 131 of *Metaplectic forms*. Their series uses an injective \(\varepsilon_1\colon\mu_n(K)\to\mathbf C^\times\) and a numerator \(X\in R\).

## Source setting

On pp. 128–129 the number field \(K\) is totally imaginary and contains the \(n\)-th roots of unity. The set \(S=S(\mathfrak A)\) consists of the finite places at which the integral ideal \(\mathfrak A\) is not a unit, and every place dividing \(n\) belongs to \(S\). Assumption (A) on p. 128 requires the ring \(R=\mathcal O_{K,S}\) of \(S\)-integers to be a principal ideal domain. The additive character \(e_0\) is a nontrivial character of \(\mathbb A_K/K\) whose local factor has conductor \(\mathcal O_v\) at every finite place \(v\notin S\). By (A) such a character exists (p. 129). For a continuous additive character \(\psi\) of the adeles, `IsKPRankTwoGaussAdditiveCharacter ψ S` states exactly these properties of \(e_0\).

## The definitions

`KPGaussLocalPowerGroup` is the product of the subgroups \(K_v^{\times n}\) for \(v\in S\) and \(v\mid\infty\), with the product of their subtype topologies. `KPGaussSeriesCharacter` is a continuous character \(\varphi\) of this product with trivial restriction to the diagonal \(U_n(\mathfrak A)\). This unit subgroup consists of the \(S\)-units lying in the indicated local power groups. At the complex places the power condition holds for every nonzero element.

The condition `KPGaussSeriesCharacter.IsHeckeExtension` describes the Hecke character denoted by \(\varphi_1^n\) on p. 131. It is unramified at every finite place outside \(S\). Its restriction to the product of \(K_v^\times\) for \(v\in S\) and \(v\mid\infty\) sends \((x_v)_v\) to \(\varphi((x_v^n)_v)\). The evaluation takes a Hecke character satisfying these conditions.

`KPGaussModulusClass` is the quotient of nonzero \(S\)-integers in the local power groups by multiplication by \(U_n(\mathfrak A)\). Its relation is induced by the quotient of \(K^\times\) by the image of this unit subgroup. For the selected modulus \(c\) in each class, `KPGaussRepresentativeFamily` specifies representatives for \((R/cR)^\times\) with the additive conductor bounds. The term `kpGaussDirichletTerm` multiplies the restricted Gauss sum on those representatives by \(\varphi(c)\).

`kpGaussDirichletSeries` takes the sum of these terms and multiplies by \(L_f(1,\varphi_1^n)=L_f(\|\cdot\|_{\mathbb A}\varphi_1^n)\). The finite \(L\)-function uses the meromorphic continuation of the Euler product over all finite places, in meromorphic normal form. This factor therefore uses the continued value at regular parameters even outside the convergence domain of its Euler product.

## Evaluation on supplied data

`kpGaussDirichletSeries` is an evaluation on supplied data. For a positive integer \(n\), it takes a number field \(K\) together with a primitive \(n\)-th root of unity in \(K\), any additive character \(\psi\) of the adeles, any family \(T\) satisfying the representative bounds for \(\psi\), and any Hecke character satisfying `KPGaussSeriesCharacter.IsHeckeExtension`. Total imaginarity of \(K\), the inclusion in \(S\) of the places above \(n\), principality of the \(S\)-integers, injectivity of \(\varepsilon\) and the condition on \(e_0\) are hypotheses of the source specialization, not of the evaluation. Outside that specialization the value can depend on the choice of \(T\), for instance when the conductor of \(\psi\) at some finite place outside \(S\) is not \(\mathcal O_v\).

The source specialization adds the following hypotheses: \(K\) is totally imaginary, no finite place outside \(S\) divides \(n\), \(R\) is principal, \(\varepsilon\) is injective and \(\psi=e_0\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`. Together with the primitive root of unity, and except for the principality of \(R\) and the injectivity of \(\varepsilon\), these are the hypotheses of `KPRankTwoGaussSumWellDefinedStatement`. That statement asserts that the restricted Gauss sum at a modulus \(c\) is the same for all admissible representative sets. It also asserts that the sum is unchanged when \(c\) is multiplied by an element of \(U_n(\mathfrak A)\). Granting that statement, and since \(\varphi\) is trivial on \(U_n(\mathfrak A)\), each term `kpGaussDirichletTerm` equals the source term \(g_{\mathfrak A}(\varepsilon_1,X,c)\varphi(c)\) at every modulus \(c\) of its class. The value of `kpGaussDirichletSeries` is then independent of \(T\). It equals \(\psi_{\mathfrak A}^{0}(\varphi,\varepsilon_1,X)\) when, in addition, the terms are summable and the continued finite \(L\)-function is regular at \(1\). Kazhdan and Patterson record absolute convergence when \(\sigma(\varphi)>3/2\) on p. 132.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–132 (PDF pp. 95–99): the setting, assumption (A) and the character \(e_0\) on pp. 128–129; the quasicharacter, its Hecke character and the definition of \(\psi_{\mathfrak A}^0\) on p. 131; absolute convergence on p. 132.
