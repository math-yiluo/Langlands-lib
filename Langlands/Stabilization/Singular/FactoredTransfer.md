# Transfer on product tests in a semisimple class

`FactoredTransferStatement` gives the product calculation for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Conjecture 5.5 on p. 380, Conjecture 6.10 and (6.10.1) on p. 384, and §§9.2–9.3 including (9.3.1) on pp. 392–393.

Work over a number field $F$. Let $G$ be affine and locally of finite type with right invariant adelic Haar measure. Use a `SemisimpleDatum` $r$ with connected reductive inner forms, represented derived groups, simply connected target derived group, and a reference section with represented connected reductive centralizer and represented centralizer in the derived group. Use an `OrbitMeasureSystem` $A$ for its geometric class. This fixes a matching adelic point, Haar factors for open subgroups and a finite level, conjugation-compatible centralizer measures and compatible quotient measures, integral conjugacy and volume one outside the level, and the centralizer box normalization. The topologies are the canonical point topologies. `IsProductTest` specifies an adelic product $\varphi$ of local functions $f_v$ compactly supported at the level and equal to the unit indicators elsewhere.

Choose arbitrary representatives for the adelic classes $b$ in this geometric class and let $P(b)$ denote their orbital integrals. For $\kappa\in r.\mathrm{parameters}$, characters $\omega_b$ of this group and complex local factors on ordinary conjugacy classes satisfying $\prod_v\Delta_v(b_v)=\omega_b(\kappa)$ with finite multiplicative support for every $b$, the assertion is
$$
\sum_b\omega_b(\kappa)e(b)P(b)=\prod_v U_v,\qquad
U_v=\sum_c\Delta_v(c)e_v(c)O_c(f_v).
$$
Here `signedFactor` is $U_v$, with local orbital coefficients zero off the matching classes. The signs are those of the connected centralizers. The function $P$ has finite support and only finitely many $U_v$ differ from one. The assertion includes convergence of both the sum and the product.

For transfer use the connected reductive centralizer in the reference derived group, an isomorphism of the relative and centralizer component groups, and adelic evaluations. Require `HasAdelicObstruction` for every $\omega_b$. `IsObstructionNormalization` requires the product condition above for every such projected obstruction character, independently of the test. Take a second group $H$ with the same group hypotheses, a datum $q$, measure system $B$ and product test $\psi$ with local functions $g_v$. Suppose at each place the local signed sum for $g_v$ with factors one equals $U_v$. Then for any representatives on $H$,
$$
\mathrm{stableOrbitalSum}_q(\psi)=\sum_b\omega_b(\kappa)e(b)P(b).
$$
The left side sums the orbital values weighted by their adelic signs. This implication isolates the summation step of (9.3.1). Both classes have adelic points and both derived groups are simply connected in this formulation. It leaves the construction of the matching data and the local identities as inputs.
