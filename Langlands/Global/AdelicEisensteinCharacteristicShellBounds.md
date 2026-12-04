# Weak constant-term estimates on characteristic shells

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\), with maximal split torus \(T\), simple relative roots \(\Delta\) and minimal standard parabolic \(P_0=M_0U_0\). Let \(K\subset G(\mathbb A)\) be an Iwasawa compact for \(P_0\) (`IsIwasawaCompact`: \(K\) compact and \(G(\mathbb A)=P_0(\mathbb A)K\)). Let \(C\) be compact Siegel factors \(\Omega_{N_0},\Omega_{M_0}\) with a compact subgroup (`CompactFactors`), \(T_0\) a base point in the real cocharacter space \(V_T\), \(\rho\) a matrix representation of \(G\), and fix the smooth archimedean structure of \(G\) and its differential commutator.

The following objects enter the conclusion.

- The minimal-shell half-modulus `minimalShellHalfModulus` \(\delta_0^{1/2}(g)\) is the character power of the half-modulus parameter of \(P_0\) at the Iwasawa height of \(g\) for \(K\).
- For \(T',S'\in V_T\) and a standard index \(Q\), `characteristicShellPoints` is the set of norm-one points \(g\in G(\mathbb A)^1\) of the form \(g=n\,m\,k\) with \(n\) in the image of \(\Omega_{N_0}\), \(m\in M_0(\mathbb A)\) and \(k\in K\). The minimal height of \(m\) must lie in Delorme's shell \(C^Q_{T'+S',T'}\) with base point \(T_0\) (`characteristicShell`, (7.13)), the intersection of the characteristic chamber for \(T_0,T'+S'\) with the \(Q\)-characteristic chamber for \(T_0,T'\).
- For a linear isomorphism \(e_T:V_T\cong\mathbb R^m\) and \(\delta>0\), the truncation sector `truncationSector` is the set of \(t\in\mathbb R^m\) with \(e_T^{-1}t\) in the real coroot span and \(\delta\|t\|\le\alpha(e_T^{-1}t)\) for every \(\alpha\in\Delta\). A cutoff \(T'\) is \(R\)-regular (`IsRegularTruncationParameter`) if it lies in the real coroot span and \(R\le\alpha(T')\) for every \(\alpha\in\Delta\).
- A weak constant term along \(Q\) (`IsWeakConstantTerm`, Delorme Definition 3.7) is the sum of the terms with unitary exponent in an automorphic exponent decomposition of the constant term along \(P_Q\).

## Statement

`EisensteinCharacteristicShellBoundsStatement` assumes

1. `EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3): continuation of the full-source Bruhat terms whose sum is the unitary weak constant term of the continued Eisenstein series) and `EisensteinImaginaryContinuationStatement` (continuation of Eisenstein series of square-integrable data with a domain of holomorphy containing the imaginary axis);
2. \(\Delta\) is nonempty, the compact subgroup of \(C\) is \(K\), and \(C\) is a rational covering (`IsRationalCovering`, Delorme (7.1));
3. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\), and for every standard index \(J\) the preimage of \(K\) in \(M_J(\mathbb A)\) is a maximal compact subgroup;
4. \(\rho\) is a closed immersion.

It then takes a proper standard index \(P\neq G\) and functions \(\Phi,\varphi:G(\mathbb A)\to\mathbb C\) such that

5. \(\Phi\) is a logarithmically square-integrable automorphic form (`IsLogSquareIntegrableAutomorphicForm`) for \(K\) and \(\rho\);
6. \(\varphi\) is a square-integrable inducing form for \(P\) (`IsSquareIntegrableInducedForm`) with \(K\) and \(\rho\);
7. \(K\) is an Iwasawa compact for \(P\), \(r\) is a root presentation of \(P\) with split tori, and \(E:\mathfrak a_{P,\mathbb C}^*\to(G(\mathbb A)\to\mathbb C)\) and \(D_E\supset i\mathfrak a_P^*\) are such that each \(\lambda\mapsto E(\lambda)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D_E\) (`IsMeromorphicInCoordinatesOn`), and \(E(\lambda)\) equals the Eisenstein series \(E(\varphi,\lambda)\) for every \(\lambda\) that is \(R\)-regular for \(r\), for some \(R\).

For linear isomorphisms \(e:\mathbb R^n\cong\mathfrak a_P^*\) and \(e_T:V_T\cong\mathbb R^m\), it concludes that there is a regularity threshold \(R_g\) with the following property. For every margin \(\delta>0\), every bounded \(B_0\subset\mathbb R^n\) and every proper standard index \(Q\neq G\) there are \(M>0\), \(\varepsilon>0\) and \(p\in\mathbb N\) such that for all \(x\in B_0\), all weak constant terms \(\chi\) of \(E(ie(x))\) and \(\chi_\Phi\) of \(\Phi\) along \(Q\), and all \(t,s\) in the truncation sector of margin \(\delta\) with \(e_T^{-1}t\) \(R_g\)-regular and \(\|s\|\le\|t\|\), every \(g\) in the shell points of \(Q\) for \(T_0\), \(T'=e_T^{-1}t\), \(S'=e_T^{-1}s\) satisfies

1. \(|E(ie(x))(g)|\le|\delta_0^{1/2}(g)|\,M(1+\|t\|)^p\);
2. \(|\Phi(g)|\le|\delta_0^{1/2}(g)|\,M(1+\|t\|)^p\);
3. \(|E(ie(x))(g)-\chi(g)|\le|\delta_0^{1/2}(g)|\,M e^{-\varepsilon\|t\|}\);
4. \(|\Phi(g)-\chi_\Phi(g)|\le|\delta_0^{1/2}(g)|\,M e^{-\varepsilon\|t\|}\).

The threshold \(R_g\) does not depend on \(\delta\), \(B_0\) or \(Q\); the minimal index \(Q=\emptyset\) is included.

## Proof

`eisensteinCharacteristicShellBounds` first collects the inputs.

- \(N>0\): for \(N=0\) every standard index would be the top index (`standardIndex_eq_top_of_rank_zero`), contradicting \(P\neq G\).
- `rootPresentationRegularityComparison` transfers the regularity threshold for \(E=E(\varphi,\cdot)\) from \(r\) to the standard presentation of \(P\).
- The exponent decomposition statement follows from parabolic Harish-Chandra finiteness (`adelicNormalizedExponentDecompositionReduction`, `parabolicHarishChandraFiniteness`), and constant terms are automorphic (`constantTermAutomorphy`).
- `characteristicShellSiegelCone` gives a Siegel setup \(j:T_s\to T\), a chamber threshold \(\tau\), a compact set \(\Omega\) and constants \(R_g,B,L>0\). For \(t,s,g\) as above it gives \(q\in P_0(F)\), \(a\) in the weak chamber and \(w\in\Omega\) with \(qg=a_Gw\) and \(\delta_0^{1/2}(g)=\delta(a)^{1/2}\), where \(\delta\) is the Siegel modulus. It also bounds the log height of \(qg\) by \(L(1+\|t\|)\), every \(|\log|\beta(a)||\) (\(\beta\in\Delta\)) by \(R=B(1+\|t\|)\), and every omitted \(\log|\alpha(a)|\) (\(\alpha\in\Delta\setminus Q\)) from below by \(\frac{\delta}{2B}R\).
- The order-zero case of `logSquareIntegrableSiegelDerivativeBounds` with trivial compact factors gives \(|\Phi(x)|\le B_\Phi\,\delta(a)^{1/2}\,h(x)^{p_\Phi}\) at Siegel points \(x=a_Gw\), where \(h\) is the adelic log height. `eisensteinUniformTemperedness` on the compact closure of \(B_0\) gives the analogous bound \(B_E\,\delta(a)^{1/2}h^{p_E}\) for \(E(ie(x))\).
- Since \(Q\neq G\), \(\Delta\setminus Q\) is nonempty. `eisensteinActualWeakTermConeDecay` with aperture \(\delta/(2B)\) gives \(B^{\mathrm{err}}_E,\varepsilon_E\) with \(|E(ie(x))(a_Gw)-\chi(a_Gw)|\le B^{\mathrm{err}}_E\,\delta(a)^{1/2}e^{-\varepsilon_ER}\) on the cone. `logSquareIntegrableWeakConstantTermExistence_of_automorphy` gives a weak constant term \(w_\Phi\) of \(\Phi\) along \(Q\), and `weightedTestWeakTermConeDecay` gives \(B^{\mathrm{err}}_\Phi,\varepsilon_\Phi\) with the analogous bound for \(\Phi-w_\Phi\).

Put \(M=1+\max(B_E,0)L^{p_E}+B_\Phi L^{p_\Phi}+B^{\mathrm{err}}_E+B^{\mathrm{err}}_\Phi\), \(\varepsilon=\min(\varepsilon_E,\varepsilon_\Phi)B\) and \(p=\max(p_E,p_\Phi)\).

For a shell point \(g\), take \(q,a,w\) from the cone geometry. Left invariance under \(q\in P_0(F)\subset G(F)\) holds for \(E(ie(x))\) (`eisensteinContinuation_leftRationalInvariant`) and for \(\Phi\) (automorphy). It holds for \(\chi\) and \(w_\Phi\) because they are automorphic for \(U_Q(\mathbb A)M_Q(F)\), which contains the rational points of \(P_0\) (`rationalImage_le_parabolicQuotientSubgroup_of_le`). The weak constant term of \(\Phi\) is unique, so \(w_\Phi=\chi_\Phi\). The four estimates at \(a_Gw\) therefore apply to \(g\), with \(\delta(a)^{1/2}=|\delta_0^{1/2}(g)|\). With \(T=1+\|t\|\ge1\), the height bound gives \(h^{p'}\le(LT)^{p'}\le L^{p'}T^p\) for \(p'\le p\), which proves 1 and 2. Since \(\varepsilon\|t\|\le\varepsilon_\bullet B(1+\|t\|)=\varepsilon_\bullet R\) for \(\bullet=E,\Phi\), one has \(e^{-\varepsilon_\bullet R}\le e^{-\varepsilon\|t\|}\), which proves 3 and 4.

## Source

These are the pointwise estimates used for (7.14)–(7.18) in the proof of Delorme's Lemma 7.2, journal pp. 26–27. The continued weak Bruhat formula and imaginary continuation, the two analytic Eisenstein inputs, are premises of this result. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
