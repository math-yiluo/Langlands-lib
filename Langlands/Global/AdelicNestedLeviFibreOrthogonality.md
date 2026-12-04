# Orthogonality of the normalized slice in a larger Levi

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\), standard indices \(I\le J\) with standard Levi subgroups \(M_I,M_J\) and inclusions \(\iota_I,\iota_J\) into \(G\), a subgroup \(K\subset G(\mathbb A)\) with preimages \(K_I,K_J\), a matrix representation \(\rho:G\to\mathrm{GL}_N\) with restriction \(\rho_J\) to \(M_J\), and the smooth archimedean structure of \(G\). Inside \(M_J\), the intrinsic standard family (`intrinsicStandardFamily`) has the index \(L\) attached to \(I\) (`intrinsicStandardIndex`), with parabolic \(P_L\), Levi \(M_L\) and inclusion \(\iota_L:M_L\to M_J\). The actual nested Levi isomorphism is \(e:M_L\cong M_I\) (`intrinsicNestedLeviIso`), and \(K_L\) is the preimage of \(K_J\) in \(M_L(\mathbb A)\).

For \(y\) in the projected coroot coordinates of \(J\) and \(k\in K\), the normalized relative Levi slice `normalizedRelativeLeviSlice` is the function
\[
 s_{y,k}(m)=\delta_{P_J}^{1/2}\bigl(a_y\,m\bigr)^{-1}\,f\bigl(a_y\,\iota_J(m)\,k\bigr)\qquad(m\in M_J(\mathbb A)),
\]
where \(a_y\) is the relative split point with coordinates \(y\).

The normalized action of a point \(a\) of the positive split component of \(P_I\) is \((a\cdot f)(g)=\delta_{P_I}(a)^{-1/2}f(ag)\) (`normalizedAction`). `HasNormOneLeviFibreOrthogonality` \(f\) along \(I\) is the property that for every \(k\in K\) and every test \(\psi\) on \(M_I(\mathbb A)\) that is automorphic (for \(M_I(F)\), the archimedean preimage of \(K_I\) and \(\rho\) restricted to \(M_I\)), invariant under the canonical positive split centre of \(M_I(\mathbb A)\) and square-integrable on the norm-one rational quotient, the function \(q\mapsto\psi(m_q)\overline{f(\iota_I(m_q)k)}\) on \(M_I(F)\backslash M_I(\mathbb A)^1\) is integrable with integral zero, \(m_q\) being the chosen representative.

## Statement

`NestedLeviFibreOrthogonalityStatement` assumes

1. \(N>0\), \(\rho\) is a closed immersion, and \(K\) is a maximal compact subgroup of \(G(\mathbb A)\);
2. \(K_J\), \(K_I\) and \(K_L\) are maximal compact subgroups of \(M_J(\mathbb A)\), \(M_I(\mathbb A)\) and \(M_L(\mathbb A)\);
3. \(f:G(\mathbb A)\to\mathbb C\) is automorphic on \(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\) (`IsAutomorphicOn`, for the archimedean preimage of \(K\) and \(\rho\));
4. \(\chi\) is a function on the positive split component of \(P_I\) with \(a\cdot f=\chi(a)f\) for every \(a\);
5. `HasNormOneLeviFibreOrthogonality` holds for \(f\) along \(I\).

It concludes that for every \(y\) and every \(k\in K\) the slice \(s_{y,k}\) is square-integrably orthogonal along \(P_L\) inside \(M_J\) (`IsSquareIntegrableOrthogonal` of the intrinsic family, with \(K_J\), \(\rho_J\) and the smooth structure of \(M_J\)). Explicitly, for every square-integrable inducing form \(\phi\) of \(P_L\) on \(M_J\) and every point \(x\) of the positive split component of \(P_L\), the integral \(\int_{K_J}\int_{M_L(F)\backslash M_L(\mathbb A)^1}\phi(xmk')\,\overline{s_{y,k}(xmk')}\,dm\,dk'\) converges absolutely and vanishes. Here \(dk'\) is the normalized Haar probability measure and \(dm\) the quotient Haar measure.

## Proof

`nestedLeviFibreOrthogonality` applies `leviSliceOrthogonality` in the intrinsic family of \(M_J\). It must show two things: the slice transforms by a scalar under the normalized action of the positive split component of \(P_L\), and the pairing with every test at the identity split point is integrable on \(K_J\times M_L(F)\backslash M_L(\mathbb A)^1\), with zero inner integral for almost every compact point.

*Covariance.* `normalizedRelativeLeviSlice_normalizedAction` identifies the normalized action of a positive split point \(a\) of \(P_L\) on \(s_{y,k}\) with the slice of the normalized action of its image in \(P_I\) (`intrinsicNestedParabolicHom`) on \(f\). Hypothesis 4 then gives the scalar \(\chi\) of that image.

*Pointwise identity.* The private lemmas evaluate the pairing integrand without unfolding large terms.

- `nestedFibre_halfModulusShift`: \(f(a_y g)=\delta_{P_I}^{1/2}(z_y)\chi(z_y)f(g)\), where \(z_y\) is the lift of \(a_y\) to the positive split component of \(P_I\) (`liftedRelativeSplitPoint`). This is hypothesis 4 at \(z_y\).
- `nestedFibre_leviInclusion`: \(\iota_I(e(m))=\iota_J(\iota_L(m))\) for norm-one \(m\in M_L(\mathbb A)^1\), from `intrinsicNestedLeviIso_hom_comp`.
- `nestedFibre_sliceEval`: for \(m\in M_L(\mathbb A)^1\) and \(k'\in K_J\), \(s_{y,k}(\iota_L(m)k')=c\,f(\iota_I(e(m))\,\iota_J(k')k)\) with \(c=\delta_{P_J}^{1/2}(a_y)^{-1}\delta_{P_I}^{1/2}(z_y)\chi(z_y)\). The argument is a norm-one point, so `normalizedRelativeLeviSlice_of_mem_normOne` applies.
- `nestedFibre_pairingEval`: the pairing integrand `squareIntegrablePairingIntegrand` at the identity split point and \((k',q)\) equals \(\bar c\,\phi(\iota_L(m_q)k')\,\overline{f(\iota_I(e(m_q))\,\iota_J(k')k)}\).

*Fibres.* `nestedNormOneLeviTests` shows that for each \(k'\in K_J\) the function \(\psi_{k'}=\phi^{\mathrm{nor}}_{k'}\circ e^{-1}\) on \(M_I(\mathbb A)\) is an admissible test in the fibre hypothesis. Here \(\phi^{\mathrm{nor}}_{k'}\) is the normalized Levi fibre `normalizedLeviFibre`, and the square integrability holds for almost every \(k'\). `nestedFibre_fibreOrthogonal` fixes such \(k'\) and applies hypothesis 5 at the compact point \(\iota_J(k')k\). This gives integrability and a zero integral on \(M_I(F)\backslash M_I(\mathbb A)^1\) for \(F(m)=\psi_{k'}(m)\overline{f(\iota_I(m)\iota_J(k')k)}\), which is left invariant under \(M_I(F)\). By `normOneRationalRestriction_comp_iso`, `normalizedLeviFibre_of_normOne` and the pointwise identity, the inner integrand at \(k'\) is \(\bar c\) times the restriction of \(F\) composed with the quotient homeomorphism \(\bar e\) (`normOneQuotientIso`). By `normOneQuotientIsoHaar`, \(\bar e\) carries \(dm\) to a positive multiple \(t\,dm_I\) of the quotient Haar measure of \(M_I\). Integrability and the vanishing integral therefore transfer (`MeasurePreserving.integral_comp`).

*Joint integrability.* `nestedFibre_pairingIntegrable` uses `exists_maximalCompact_rightTranslate_decomposition` for \(\phi\) on \(M_J\) and for \(f\) on \(G\). It writes right translates by compact points as finite combinations of fixed translates with coefficients depending on the compact point. By the pointwise identity, the inner integrands for all \(k'\) lie in the finite-dimensional span of the products of these fixed translates. They are continuous in \(k'\), so `integrable_compactProduct_of_ae_fibres` upgrades almost-everywhere fibre integrability to integrability on the product \(K_J\times M_L(F)\backslash M_L(\mathbb A)^1\). The quotient of \(M_L\) has finite measure and \(K_J\) carries a probability measure.

## Source

This is the passage from proper Eisenstein orthogonality on the norm-one group in Delorme (4.6) to the normalized lower pairing used in the induction of Lemma 7.2, journal p. 29, with the normalized restrictions (3.5)–(3.6), journal p. 14. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
