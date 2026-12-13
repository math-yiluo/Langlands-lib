# Local smoothness of orbital integrals of compact tests

`contDiffAt_cartanOrbitalIntegral_compact` treats the unweighted integral on the base Cartan subgroup $H$ in the norm-one group $G_0$. It proves smoothness in exponential coordinates at every $b$ where the positive noncompact imaginary root characters avoid one. This is the locus for the compact-wall extension in Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2, printed pp. 579–580. The argument here uses local compact support and the assumed compatibility of the three measures.

The elliptic Cartan subgroup lies in the maximal compact subgroup. By `eq_zero_of_fixed_ellipticCartan`, $b$ fixes no nonzero polar vector of the norm-one group. Apply `exists_isCompact_conjugators` with the image of the closed support of $f$ in the ambient group. For every $y$ sufficiently near $b$, the function $x\mapsto f(x^{-1}yx)$ vanishes off one compact set $T\subset G_0$.

For $y\in H$ in this neighborhood, commutativity of $H$ makes the integrand constant on $Hx$. Its subgroup average therefore equals the descended function times $\mu_H(H)$. This mass is finite and positive because $H$ is compact and $\mu_H$ is Haar. The integral formula in `IsCompatible` applies to the continuous compactly supported integrand and gives

$$
\int_{H\backslash G_0} f(x^{-1}yx)\,d\nu(Hx)
 = \mu_H(H)^{-1}\int_T f(x^{-1}yx)\,d\mu(x).
$$

For the quotient integration convention see `QuotientMeasure` and Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed. (2015), §2.6, printed pp. 60–63. The average here uses right-invariant subgroup measure on the fibres $Hx$.

The right side is smooth in the ambient norm-one group variable. Transport the test function to the closed linear group used for its exponential charts. Inversion and multiplication make the integrand jointly smooth there. The pullback of Haar measure to the compact subtype $T$ is finite, and the inclusion into the linear group is continuous. Thus `CompactManifoldVectorIntegral.contMDiff_weightedIntegral` applies with constant weight one. Finally compose with the linear inclusion of the Cartan exponential coordinates into the norm-one Lie algebra. Continuity of the Cartan exponential gives the required local equality at zero.
