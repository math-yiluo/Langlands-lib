# The lowest compact type on the connected norm-one group

`discreteSeriesLowestKType` proves the [lowest compact type theorem](DiscreteSeriesLowestKTypeStatement.md) for a group of inner type whose norm-one subgroup $H={}^{0}G$ is connected. The weight convention and the two assertions come from Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition (2000), II.5.1–5.2, printed p. 40. The extension to $H$ uses the central product in their proof of II.5.4, printed p. 41.

The proof applies `discreteSeriesLowestKTypeReduction` with three theorems. First, `discreteSeriesParametrization` places the centre of $H$ in the compact Cartan and gives its scalar action by restriction of a character with differential $\lambda-\rho$. Thus the centre is compact. Second, `compactCentreDerivedProduct` for `R.zeroReductive hR` expresses $H$ as the product of its derived group $D$ and its connected centre with finite central kernel. With probability Haar measure on the central torus and the corresponding Haar measure on $D$, restriction preserves square integrability. The scalar central action preserves irreducibility on restriction. Averaging the regular character against the inverse central character gives the character on $D$ with the restricted parameter $\lambda_D$.

Third, [the semisimple theorem](SemisimpleDiscreteSeriesLowestKTypeProof.md) applies to the induced linear structure on $D$ with the same representation universe. Its regular shifted parameters follow Schmid, *Some properties of square-integrable representations of semisimple Lie groups* (1975), printed pp. 535–537, (1.1)–(1.4).

Let $p$ project the Cartan algebra onto its derived summand. Each derived root pulls back along $p$, preserving positivity and compactness. In particular $\rho$ vanishes on the central summand, so the central differential there is just $\lambda$. Writing $\lambda_Z$ for this part extended by zero on the derived summand gives
$$
(\lambda_D+\rho_D-2\rho_{K,D})\circ p+\lambda_Z
=\lambda+\rho-2\rho_K.
$$
For each Harish-Chandra action on the original representation the reduction identifies the corresponding highest spaces under this shift. The lowest space therefore has complex dimension one. In the difference between any occurring weight and the lowest weight, the central shifts cancel. Pulling back the derived list of positive roots term by term gives the required list for $H$.
