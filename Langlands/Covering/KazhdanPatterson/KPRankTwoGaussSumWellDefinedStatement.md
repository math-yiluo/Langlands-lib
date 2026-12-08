# Well-definedness of the restricted Gauss sum

In Kazhdan and Patterson's rank-two example, \(S=S(\mathfrak A)\) is a finite set of places containing those dividing \(n\), and the additive character \(\psi\) of \(\mathbb A_K/K\) has conductor \(\mathcal O_v\) at each finite place outside \(S\). `IsKPRankTwoGaussAdditiveCharacter` expresses the conductor condition by the annihilator of \(\mathcal O_v\) under multiplication and \(\psi_v\).

`kpGaussLocallyNthPowers` is the group of field units that are \(n\)-th powers at the finite places of \(S\) and at infinity. `kpGaussModulusUnits` is its preimage in the \(S\)-integer unit group. Over a totally imaginary number field this gives \(U_n(\mathfrak A)\), since every nonzero complex number is an \(n\)-th power.

`KPRankTwoGaussSumWellDefinedStatement` makes explicit the well-definedness used on pp. 131–133. For any \(X,c\in\mathcal O_{K,S}\) with \(c\ne0\), there exists a finite set of representatives of \((\mathcal O_{K,S}/c\mathcal O_{K,S})^\times\) satisfying the local bound for \(Xd/c\) at each \(v\in S\). For any \(u\in U_n(\mathfrak A)\), the sums for \(c\) and \(cu\) agree on any two allowed representative sets. The case \(u=1\) expresses independence of the representatives at fixed modulus. The unit invariance accounts for the multiplicative indexing of the series in §II.3.

The representative bound can be achieved by additive approximation on each residue class. At a finite prime outside \(S\) dividing \(c\), the Hilbert factor is unchanged by replacing \(d\) with another representative because their quotient is a principal unit and \(n\) is invertible there. The change in the additive phase is trivial by the bounds at \(S\), integrality outside \(S\), and triviality of \(\psi\) on \(K\). For the change from \(c\) to \(cu\), multiply the representatives by \(u\). This preserves the additive arguments. The restricted Hilbert factors involving \(u\) cancel by the product formula because \(u\) is an \(n\)-th power at the places in \(S\) and at infinity, and the tame symbol is trivial on pairs of units away from the support of \(c\).

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–133 (PDF pp. 95–100), especially the representative condition and \(U_n(\mathfrak A)\) on pp. 129–131 and the well-definedness and representative changes on pp. 132–133.
