# Weak constant-term approximation of a logarithmically weighted test

## Statement

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\), with maximal split torus \(T\), simple relative roots \(\Delta\), a subgroup \(K\) of \(G(\mathbb A)\), a matrix representation \(\rho:G\to\mathrm{GL}_N\), the smooth archimedean structure of relative dimension \(d\) and its differential commutator, and a torus \(T_s\) with a homomorphism \(j:T_s\to T\). For a point \(a\) of the positive (intrinsic) subgroup of \(T_s(\mathbb A)\) write \(a_G\) for its image in \(G(\mathbb A)\) under \(T_s\to T\to G\) (`positiveMap`), \(|\beta(a)|\) for the adelic norm of the character \(\beta\circ j\) at \(a\), and \(\log|\beta(a)|\) for its real logarithm (`logNormHom`). The Siegel modulus `siegelModulus` is \(\delta(a)=\prod_{\beta>0}|\beta(a)|^{\dim\mathfrak g_\beta}\), the product over the positive relative roots, and the weak chamber with threshold \(t>0\) (`weakSimpleRootChamber`) is the set of \(a\) with \(t\le|\beta(a)|\) for every \(\beta\in\Delta\).

`WeightedTestWeakTermConeDecayStatement` assumes

1. \(K\) is an Iwasawa compact for the minimal standard parabolic, \(G(\mathbb A)=P_0(\mathbb A)K\) (`IsIwasawaCompact`), and \(K\) is a maximal compact subgroup of \(G(\mathbb A)\);
2. \(\rho\) is a closed immersion of group schemes and \(N>0\);
3. \((T,i,\nu,T_s,j)\) is a Siegel algebraic setup (`IsSiegelAlgebraicSetup`);
4. \(\Phi:G(\mathbb A)\to\mathbb C\) is a logarithmically square-integrable automorphic form (`IsLogSquareIntegrableAutomorphicForm`): it is automorphic for \(G(F)\), the archimedean preimage of \(K\) (the archimedean points whose image with identity finite component lies in \(K\)) and \(\rho\); it transforms under the canonical positive split-centre subgroup of \(G(\mathbb A)\) by a unitary character \(\exp\langle i\nu_0,H_G(\cdot)\rangle\); and for some \(m\) the quotient \(\Phi(y)/h(y)^m\) by the \(m\)-th power of the rational log height \(h\) attached to \(\rho\) (`rationalLogHeight`) is in \(L^2\) on \(G(F)\backslash G(\mathbb A)\) for the quotient of Haar measure, evaluated at chosen representatives;
5. \(J\) is a standard index with parabolic \(P=P_J\), and \(\chi\) is a weak constant term of \(\Phi\) along \(P\) (`IsWeakConstantTerm`, Delorme Definition 3.7): there are a finite set \(s\) of complex character parameters of \(P\) and functions \(c_\lambda\) forming an automorphic exponent decomposition of the constant term \(\Phi_P=\sum_{\lambda\in s}c_\lambda\), and \(\chi\) is the sum of the \(c_\lambda\) with \(\operatorname{Re}\lambda=0\);
6. \(\delta>0\) is an aperture, \(t>0\) a chamber threshold and \(\Omega\subset G(\mathbb A)\) a compact set.

It concludes that there are \(B\ge0\) and \(\varepsilon>0\) such that for every \(a\) in the weak chamber with threshold \(t\), every \(w\in\Omega\) and every \(R\ge0\) with

- \(|\log|\beta(a)||\le R\) for every \(\beta\in\Delta\), and
- \(\delta R\le\log|\alpha(a)|\) for every \(\alpha\in\Delta\setminus J\),

one has
\[
 \|\Phi(a_Gw)-\chi(a_Gw)\|\le B\,\delta(a)^{1/2}\,e^{-\varepsilon R}.
\]

## Proof

`weightedTestWeakTermConeDecay` combines two estimates.

*Full constant term.* `weightedTestConstantTermConeDecay` gives \(B_0\ge0\) and \(\varepsilon_0>0\) with \(\|\Phi(a_Gw)-\Phi_P(a_Gw)\|\le B_0\,\delta(a)^{1/2}e^{-\varepsilon_0R}\) under the same hypotheses on \(a,w,R\).

*Nonunitary components.* Let \(S\subset s\) be the set of \(\lambda\) with \(\operatorname{Re}\lambda\neq0\) (`parameterRealPart`). By definition of the weak constant term, \(\Phi_P-\chi=\sum_{\lambda\in S}c_\lambda\). For each \(\lambda\in S\) with \(c_\lambda\neq0\) we find \(B_\lambda\ge0\), \(\eta_\lambda>0\) with \(\|c_\lambda(a_Gw)\|\le B_\lambda\,\delta(a)^{1/2}e^{-\eta_\lambda R}\); if \(c_\lambda=0\) take \(B_\lambda=0\).

- `exists_siegelFundamentalRays` gives positive torus points \(r_\beta\), \(\beta\in\Delta\), with \(\log|\beta(r_\beta)|>0\), \(\log|\beta'(r_\beta)|=0\) for \(\beta'\neq\beta\), all powers of \(r_\beta\) in the weak chamber with threshold \(1\), and, for every \(\alpha\notin J\), \(r_\alpha\) the image of a point of the positive split component of \(P\). Choose such points \(b_\alpha\) in the positive subgroup of the split component \(A_J(\mathbb A)\) for the roots \(\alpha\) omitted from \(J\) (`relativeSimpleRoots`). By `characterLog_splitComponent_restrict_of_same_image`, the character logarithm of \(b_\alpha\) at the restriction of \(\beta\) equals \(\log|\beta(r_\alpha)|\). So \(b_\alpha\) has nonzero logarithm at \(\alpha\) and zero logarithm at the other omitted roots.
- Logarithmic square integrability gives Siegel chamber growth of \(\Phi\) (`hasSiegelChamberGrowth_of_logSquareIntegrable`, with the published derivative bounds `logSquareIntegrableSiegelDerivativeBounds`), and hence of \(\Phi_P\) (`hasSiegelChamberGrowth_constantTerm`).
- `weakCentralSupport`, applied to the unitary central character of \(\Phi\) through `isWeakConstantTerm_top`, shows that \(|\lambda|=1\) on the lift of the positive split centre of \(G\). `norm_parameterPower_le_one_on_siegelRay` shows from the growth of \(\Phi_P\) that \(|\lambda(b_\alpha)|\le1\) for every omitted \(\alpha\).
- `siegelExponentRayDetection` then gives an omitted root \(\alpha\) with \(|\lambda(b_\alpha)|<1\).
- The component \(c_\lambda\) lies in the split-component orbit span of \(\Phi_P\) (`exponentComponent_mem_splitComponentOrbitSpan`), so it has Siegel chamber growth (`hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan`). Applied to the singleton decomposition \(\{\lambda\}\), `exists_siegelChamberRayDecay_of_exponentDecomposition` with the strict inequality on the ray \(r_\alpha\) gives \(\varepsilon>0\), \(m\) and \(B\ge0\) with \(\|c_\lambda(a_Gw)\|\le B\,\delta(a)^{1/2}(1+R)^m e^{-\varepsilon\log|\alpha(a)|}\) on the chamber with threshold \(t\), for \(w\in\Omega\).
- The cone inequality \(\log|\alpha(a)|\ge\delta R\) gives \(e^{-\varepsilon\log|\alpha(a)|}\le e^{-2\eta R}\) with \(\eta=\varepsilon\delta/2\). `ChamberDecay.exists_one_add_pow_mul_exp_neg_le` gives \(D\) with \((1+R)^me^{-\eta R}\le D\) for \(R\ge0\). Hence \(B_\lambda=B\max(D,0)\) and \(\eta_\lambda=\eta\) work.

*Assembly.* Let \(\eta>0\) be the minimum of the finitely many \(\eta_\lambda\) (or \(1\) if \(S\) is empty), \(C=\sum_{\lambda\in S}B_\lambda\) and \(\varepsilon=\min(\varepsilon_0,\eta)\). Since \(\Phi-\chi=(\Phi-\Phi_P)+\sum_{\lambda\in S}c_\lambda\), the triangle inequality and monotonicity of \(u\mapsto e^{-uR}\) give the stated bound with \(B=B_0+C\).

## Source

This is the weighted-test estimate used in the proof of Delorme's Lemma 7.2, journal p. 27, where the full constant-term approximation and the decay of the nonunitary components yield the weak constant-term approximation. The full constant-term part and the exponent analysis follow Lemmas 5.1–5.2, journal pp. 18–19. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
