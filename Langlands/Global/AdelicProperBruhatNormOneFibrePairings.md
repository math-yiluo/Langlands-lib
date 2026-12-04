# Orthogonality of proper-target Bruhat terms in each Levi fibre

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\), a target standard index \(Q\) with standard Levi \(M=M_Q\) and inclusion \(\iota:M\to P_Q\to G\), a subgroup \(K\) of \(G(\mathbb A)\) with \(K_M=\iota^{-1}(K)\), a matrix representation \(\rho\) of \(G\) with restriction \(\rho_M=\rho\circ\iota\), and the smooth archimedean structure of \(G\) with its differential commutator. Write \(Q_M=M(F)\backslash M(\mathbb A)^1\) for the norm-one rational quotient of \(M\) with quotient Haar measure `normOneRationalQuotientHaarMeasure` \(dm\), and \(m_q\in M(\mathbb A)^1\) for the chosen representative of \(q\in Q_M\).

`HasNormOneLeviFibreOrthogonality` \(f\), for \(f:G(\mathbb A)\to\mathbb C\), means: for every \(k\in K\) and every \(\psi:M(\mathbb A)\to\mathbb C\) that

1. is automorphic on \(M\) (`IsAutomorphicFunctionOn`) for \(M(F)\), the archimedean preimage of \(K_M\) (archimedean points of \(M\) whose image with identity finite component lies in \(K_M\)), \(\rho_M\), and the smooth structure and differential calculus of \(M\);
2. is left invariant under the canonical positive split-centre subgroup of \(M(\mathbb A)\); and
3. has norm-one rational restriction in \(L^2(Q_M,dm)\),

the function \(q\mapsto\psi(m_q)\,\overline{f(\iota(m_q)k)}\) is \(dm\)-integrable and its integral is zero.

## Statement

`ProperBruhatNormOneFibrePairingsStatement` fixes a source standard index \(I\), standard Bruhat data \(b\) from \(I\) to \(Q\) (`StandardBruhatConstantTermData`: a Coxeter realization of the relative Weyl group with rational representatives of the minimal double coset elements), Iwasawa conditions \(G(\mathbb A)=P_0(\mathbb A)K=P_I(\mathbb A)K\) with \(K\) compact, a root presentation \(r\) of \(P_I\) (`ParabolicRootPresentation`, with Levi \(M_I\) and split component \(A_I\)) whose maximal split torus embedding and whose map from the split component to that torus are monomorphisms (the two `Mono` instances), whose relative Weyl group is finite (the `Fintype` instance), and whose split component \(A_I\) and torus are split tori, and assumes:

1. `EisensteinImaginaryContinuationStatement` (meromorphic continuation of Eisenstein series of square-integrable inducing data with a domain of holomorphy containing the imaginary axis);
2. `ProperEisensteinNormOneOrthogonalityStatement` (Delorme (4.6) on the norm-one quotient);
3. `IntertwiningSquareIntegrableExpansionStatement` (finite expansion of intertwining operators on square-integrable inducing data with meromorphic coefficients);
4. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\) and \(K_M\) a maximal compact subgroup of \(M(\mathbb A)\);
5. \(K_M\) is an Iwasawa compact for the minimal parabolic of the intrinsic standard family of \(M\) (`intrinsicStandardFamily`);
6. \(\rho\) is a closed immersion;
7. \(\varphi\) is a square-integrable inducing form for \(P_I\) (`IsSquareIntegrableInducedForm`) with \(K\), \(\rho\) and the smooth structure of \(G\);
8. \(w\) is a full-source Bruhat index (`FullSourceIndex`: a minimal double coset representative whose source intersection index is \(I\)) whose target intersection index \(I_w\) (`targetIndex`) is strictly smaller than \(Q\);
9. \(\mathrm{term}:\mathfrak a_{I,\mathbb C}^*\to(G(\mathbb A)\to\mathbb C)\) and \(D\) contains the imaginary axis \(i\mathfrak a_I^*\). For each \(g\), \(\lambda\mapsto\mathrm{term}(\lambda)(g)\) is meromorphic on the whole parameter space in linear coordinates with domain of holomorphy \(D\) (`IsMeromorphicInCoordinatesOn`);
10. there is \(R\) such that \(\mathrm{term}(\lambda)\) equals the Bruhat summand `StandardBruhatConstantTermData.summand` of \(w\), \(\varphi\), \(\lambda\) for every \(R\)-regular \(\lambda\) (`ParabolicRootPresentation.IsRegularParameter`: \(R<B(\operatorname{Re}\lambda|_{A_I},\alpha)\) for every root \(\alpha\) of the source split component \(A_I\) occurring in the unipotent radical, where \(\operatorname{Re}\lambda|_{A_I}\) is the restriction of the real part of \(\lambda\) to \(A_I\) and \(B\) is the positive definite form on \(X^*(A_I)\otimes\mathbb R\) induced from the presentation's maximal split torus, `weylInducedCharacterForm`). This summand is the sum over the target rational parabolic cosets of the intertwining integral of the constant term of \(\varphi\) in the piece \(w\), computed with the minimal Iwasawa datum.

It concludes that for every real parameter \(x\in\mathfrak a_I^*\), `HasNormOneLeviFibreOrthogonality` holds for \(\mathrm{term}(ix)\).

## Proof

`properBruhatNormOneFibrePairings` passes to the intrinsic standard family of \(M\). Let \(L\) be the intrinsic standard index of \(I_w\le Q\) (`intrinsicStandardIndex`). Since \(I_w<Q\), \(L\) is not the top index, so the intrinsic parabolic \(P_L\) is a proper subgroup of \(M\).

`fullSourceBruhatSummandLowerContinuation` supplies a finite index set \(\kappa\), square-integrable inducing forms \(v_a\) for \(P_L\) on \(M\) (with \(K_M\) and \(\rho_M\)), coefficients \(c_a'(\lambda)\), meromorphic in linear coordinates with one domain of holomorphy \(D'\) containing the imaginary axis, continuous bounded functions \(c_a\) on \(K\), and a transported parameter map \(\lambda\mapsto\lambda_L\) taking the imaginary axis to the imaginary axis. Together they give the following identity: for every continuation \(\mathrm{term}\) as in hypotheses 9–10, every continuation \(E_a\) of the Eisenstein series \(E(v_a,\cdot)\) on \(M\), every \(\lambda\in D\cap D'\) with \(\lambda_L\) in the domain of the \(E_a\), every split coordinate \(y\), every \(k\in K\) and every \(m\in M(\mathbb A)\), the normalized relative Levi slice `normalizedRelativeLeviSlice` of \(\mathrm{term}(\lambda)\) at \(y,k,m\) equals the transported character at the lifted split point times \(\sum_a c_a'(\lambda)\,c_a(k)\,E_a(\lambda_L)(m)\).

Hypothesis 1, applied in \(M\) to \(P_L\) and the \(v_a\), gives continuations \(E_a\), meromorphic in linear coordinates with one domain of holomorphy \(D_E\) containing the imaginary axis and equal to \(E(v_a,\cdot)\) for sufficiently regular parameters. At the split coordinate \(0\) the relative split point and its lift are the identity, the character power is \(1\), and on norm-one points \(m\) the normalized slice is \(\mathrm{term}(\lambda)(\iota(m)k)\) (`normalizedRelativeLeviSlice_of_mem_normOne`). Hence, for \(\lambda=ix\) and \(\lambda_L=i\mu\),
\[
 \mathrm{term}(ix)(\iota(m)k)=\sum_{a\in\kappa}c_a'(ix)\,c_a(k)\,E_a(i\mu)(m)\qquad(m\in M(\mathbb A)^1).
\]

For a test \(\psi\) as in the definition, hypothesis 2 applied in \(M\) to the proper parabolic \(P_L\), the form \(v_a\), its continuation \(E_a\), the parameter \(\mu\) and central translate \(1\) shows that \(q\mapsto E_a(i\mu)(m_q)\,\overline{\psi(m_q)}\) is integrable on \(Q_M\) with integral zero (`normOneCuspidalPairingIntegrand`). The finite linear combination \(U(q)=\sum_a c_a'(ix)c_a(k)E_a(i\mu)(m_q)\overline{\psi(m_q)}\) is therefore integrable with integral zero. By the displayed identity, \(\psi(m_q)\,\overline{\mathrm{term}(ix)(\iota(m_q)k)}=\overline{U(q)}\). Complex conjugation preserves integrability and maps the zero integral to zero.

## Source

This is a derived, fixed-fibre application of Delorme's (4.1)–(4.3) and (4.6), journal pp. 16–17, to the proper-target Bruhat terms of the constant term of a continued Eisenstein series. The full pairing argument for (4.6) is on journal pp. 17–18, and the absolute convergence of the pairings is (3.7), journal p. 15. The finite-dimensional intertwining input is the one discussed before (4.1), in the formulation of Lapid, §2, p. 312. Delorme explicitly excludes these Weyl terms immediately before Proposition 7.8, journal p. 33. The Lean statement is conditional on the three named analytic inputs and covers every compact translate. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107); E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011).
