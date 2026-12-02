# The slice criterion for automorphy, from smoothness along an Iwasawa subgroup: proof

The module `Langlands.Global.AdelicParabolicSliceAutomorphyReduction` proves
`Langlands.Global.ParabolicSliceAutomorphyCriterionReductionStatement` (module
`Langlands.Global.AdelicParabolicSliceAutomorphyReductionStatement`) as the theorem
`Langlands.Global.parabolicSliceAutomorphyCriterionReduction`:

`IwasawaFiniteSmoothnessStatement.{0} → ParabolicSliceAutomorphyCriterionStatement`.

The premise (module `Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement`) is not proved
here. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Notation

\(G\) is a group scheme over a number field \(F\), `fam` a standard parabolic family of \(G\) and
\(J\) a standard index, with standard parabolic \(P_J\) (`fam.P J`, embedded by `fam.p J`), Levi
subgroup \(M_J\) (`fam.M J`, embedded by `fam.l J ≫ fam.p J`) and unipotent radical \(U_J\)
(`fam.U J`, embedded by `fam.iU J ≫ fam.p J`). \(K\) is a compact subgroup of \(G(\mathbb A)\) as
in the conclusion, \(K_\infty\) its inverse image in \(G(\mathbb A_\infty)\). For a function
\(\psi\) and a parameter \(\lambda\), \(\psi_\lambda=\) `hK.parameterTwist ψ λ` is
\(\psi_\lambda(g)=\psi(g)\,m_{P_J}(g)^\lambda\), with the Iwasawa height power
\(m_{P_J}(g)^\lambda=\) `hK.heightPower λ g`. We write \(\rho_{P_J}=\) `halfModulusParameter F
(fam.P J)`, so that \(m_{P_J}(m)^{\rho_{P_J}}=\delta_{P_J}(m)^{1/2}\) on \(M_J(\mathbb A)\).

## Auxiliary results

They are in the namespace `Langlands.Global.ParabolicSliceAutomorphy`. In each, \(\iota\) and
\(\iota_U\) denote the maps \(M_J(\mathbb A)\to G(\mathbb A)\) and
\(U_J(\mathbb A)\to G(\mathbb A)\).

- `exists_map_eq_radical_mul_leviProjection`: every \(q\in P_J(\mathbb A)\) is
  \(\iota_U(u)\,\iota(\pi(q))\) for some \(u\in U_J(\mathbb A)\), where \(\pi=\)
  `fam.leviProjection J`. The Levi and radical components of \(q^{-1}\)
  (`leviComponent`, `radicalComponent`, `leviComponent_mul_radicalComponent`) give
  \(q=u'^{-1}m'^{-1}\), and \(\pi(q)=m'^{-1}\) because \(\pi\) kills \(U_J\) and is the identity on
  \(M_J\) (`fam.leviProjection_radical`, `fam.leviProjection_levi`).
- `exists_map_mul_radical_eq`, `exists_levi_mul_radical_eq`: conjugation by a point of
  \(P_J(\mathbb A)\), or of \(M_J(\mathbb A)\), preserves the image of \(U_J(\mathbb A)\), since
  \(U_J\) is normal in \(P_J\) (`(fam.isUnipotentRadical J).1.isNormal`).
- `exists_radical_levi_compact`: if \(P_J(\mathbb A)K=G(\mathbb A)\), every \(g\in G(\mathbb A)\) is
  \(\iota_U(u)\,\iota(m)\,k\) with \(k\in K\) (`IsIwasawaCompact.exists_eq` and the first item).
- `parameterTwist_levi_mul`: for \(k\in K\),
  \(f_{-\rho_{P_J}}(\iota(m)k)=\delta_{P_J}(m)^{-1/2}f(\iota(m)k)\), which is
  `normalizedLeviValue (fam.p J) (fam.l J) f m k`. The height power is right \(K\)-invariant
  (`IsIwasawaCompact.heightPower_mul_right`) and on the image of \(P_J(\mathbb A)\) it is the
  character power of the point (`IsIwasawaCompact.height_map`).
- `finite_quotient_iInf`: the intersection of finitely many ideals of finite codimension in a
  commutative \(\mathbb C\)-algebra has finite codimension (the quotient embeds into the product
  of the quotients).
- `isCenterFiniteFunction_of_leviSlices` (**\(\mathfrak z\)-finiteness**). Let \(\varphi\) be
  left invariant under \(U_J(\mathbb A)\), and let \(\varphi(\iota(m)k)=\sum_i c_i(k)\,s_i(m)\) for
  \(m\in M_J(\mathbb A)\), \(k\in K\), with finitely many smooth, \(\mathfrak z\)-finite functions
  \(s_i\) on \(M_J(\mathbb A)\). Then \(\varphi\) is \(\mathfrak z\)-finite on \(G(\mathbb A)\).
  The proof takes the finite algebra map \(p\colon\mathfrak z(\mathfrak g)\to\mathfrak z(\mathfrak m)\)
  of `parabolicLeviCenterRestriction` (module
  `Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof`) at the translate \(a=1\). It sets
  \(I=\bigcap_iI_i\), where \(I_i\) is an annihilating ideal of finite codimension of \(s_i\). Then
  \(p^{-1}(I)\) has finite codimension (`finite_quotient_iInf`,
  `Langlands.Algebra.quotientFinite_comap`). Let \(z\in p^{-1}(I)\), let \(b\) be a finite point,
  and let \(\Phi\) be the infinite slice of \(\varphi\) at \(b\). The value of \(z\Phi\) at
  \(g\in G(\mathbb A_\infty)\) is the value at \(1\) of \(R(g)(z\Phi)=z\,R(g)\Phi\)
  (`plotSmoothCenterAction_rightTranslation`, with \(G\) connected reductive). The function
  \(R(g)\Phi\) is left invariant under \(U_J(\mathbb A_\infty)\) (`functionInfiniteSlice_unipotent_mul`),
  so its value at \(1\) equals that of the Levi restriction
  \(p(z)\,\bigl(R(g)\Phi\bigr)|_{M_J}\). Writing the point \((g,b)\) as \(\iota_U(u)\iota(m_1)k\)
  (`exists_radical_levi_compact`) and moving \(\iota_U(u)\) past
  \(M_J(\mathbb A_\infty)\) (`exists_levi_mul_radical_eq`), the restriction is
  \(\sum_ic_i(k)\,R(m_{1,\infty})S_i\), where \(S_i\) is the infinite slice of \(s_i\) at the finite
  part of \(m_1\). Each \(p(z)\in I_i\) commutes with \(R(m_{1,\infty})\) and kills \(S_i\), so the
  value is \(0\).
- `exists_levi_height_le` (**height of the Levi component**). For a closed matrix embedding
  `rho` with \(N>0\), there are \(E\ge0\) and \(j\) such that every \(g\) is
  \(\iota_U(u)\iota(m)k\) with \(\mathrm{ht}_{M_J}(m)\le E\,\mathrm{ht}_G(g)^j\), the heights being
  `adelicHeight` for `rho` and its restriction to \(M_J\). Write \(g=p(q)k\). The height of
  \(q\) for `fam.p J ≫ rho` equals \(\mathrm{ht}_G(gk^{-1})\le\mathrm{ht}_G(g)\cdot L_0\)
  (`adelicHeight_map_eq_adelicHeight_comp`, `adelicHeight_mul_le`), where \(L_0\) bounds the height
  on the compact set \(K\) (`continuous_adelicHeight`). The Levi retraction \(P_J\to M_J\)
  (`leviRetraction`) followed by `rho` is dominated by the closed embedding `fam.p J ≫ rho`
  (`closedImmersionAdelicHeightDomination`).
- `hasModerateGrowthFunction_of_leviSlices` (**moderate growth**). With \(\varphi\), \(c_i\),
  \(s_i\) as above, the \(c_i\) continuous on \(K\) and the \(s_i\) of moderate growth for the
  restriction of `rho`, \(\varphi\) has moderate growth for `rho`. In terms of heights
  (`hasModerateGrowthFunction_iff_hasHeightGrowth`): if \(|s_i(m)|\le C_i\,\mathrm{ht}(m)^{r_i}\),
  \(|c_i|\le B_i\) on the compact \(K\) with \(B_i\ge0\), and \(R=\sum_ir_i\), then for
  \(g=\iota_U(u)\iota(m)k\) as in `exists_levi_height_le` (so \(\varphi(g)=\varphi(\iota(m)k)\)),
  \(|\varphi(g)|\le D\,\mathrm{ht}(m)^R\le D\,E^R\,\mathrm{ht}(g)^{jR}\) with
  \(D=\sum_iB_iC_i\), using \(\mathrm{ht}\ge1\).

## The main proof (`parabolicSliceAutomorphyCriterionReduction`)

Assume the premise and the hypotheses of `ParabolicSliceAutomorphyCriterionStatement`.

1. *Iwasawa decomposition for \(P_J\).* The hypothesis on \(K\) for the minimal standard
   parabolic gives `IsIwasawaCompact (fam.p J) K` (`fam.isIwasawaCompact_of_bot`).
2. *Trivial case.* If the matrix size \(N\) of `rho` is \(0\), the adelic points form a trivial
   group (`subsingleton_adelicGroupPoints_of_closed_zeroMatrix`) and
   `isAutomorphicFunctionOn_of_subsingleton` applies with a constant bound. From now on \(N>0\).
3. *The twist.* Put \(\varphi=f_{-\rho_{P_J}}\). It is left invariant under
   \(U_J(\mathbb A)M_J(F)\) (`IsIwasawaCompact.isLeftInvariantUnder_parameterTwist`), continuous
   (`IsIwasawaCompact.continuous_parameterTwist`), right invariant under the open subgroup
   \(L\cap\mathrm{pr}_f(K)\) of \(G(\mathbb A_f)\) (`IsMaximalCompactSubgroup.isOpen_finite`,
   `IsMaximalCompactSubgroup.map_finite_le_comap_ofFinite`, `heightPower_mul_right`), and
   \(K_\infty\)-finite (`IsIwasawaCompact.isInfiniteSubgroupFiniteFunction_parameterTwist`). By
   `parameterTwist_levi_mul` and `exists_map_eq_radical_mul_leviProjection`,
   \(\varphi(p(q)k)\) is the normalized slice of \(f\) at \(k\), evaluated at the Levi projection
   of \(q\in P_J(\mathbb A)\).
4. *Smoothness.* The premise applies to \(\varphi\), \(P=P_J\) and \(K\). For \(k\in K\) and
   \(b\in P_J(\mathbb A_f)\), the function \(a\mapsto\varphi(p(a,b)k)\) on \(P_J(\mathbb A_\infty)\)
   is the infinite slice of the normalized slice \(f_k\) at the finite Levi component of \(b\),
   composed with the Levi retraction on archimedean points
   (`Automorphic.GroupSchemeFunctions.map_pair`). It is plot-smooth because \(f_k\) is smooth and
   composing with the points of a homomorphism preserves plot-smoothness
   (`comp_affinePointsTarget_mem_infinitePlotSmoothFunctions`). So \(\varphi\) is smooth.
5. *Smoothness of \(f\).* \(f=\varphi_{\rho_{P_J}}\) (`IsIwasawaCompact.heightPower_neg_mul_self`),
   so \(f\) is smooth (`IsIwasawaCompact.isAdelicSmoothFunction_parameterTwist`).
6. *Finitely many slices.* As \(f\) is smooth and \(K_\infty\)-finite, `normalizedLeviSliceBasis`
   gives \(k_1,\dots,k_n\in K\) and continuous \(c_i\) on \(K\) with
   \(f_k=\sum_ic_i(k)\,f_{k_i}\). With step 3,
   \(\varphi(\iota(m)k)=\sum_ic_i(k)\,f_{k_i}(m)\).
7. *Automorphy of \(\varphi\).* The slices \(f_{k_i}\) are automorphic on \(M_J\), hence smooth,
   \(\mathfrak z\)-finite and of moderate growth. `isCenterFiniteFunction_of_leviSlices` and
   `hasModerateGrowthFunction_of_leviSlices` give \(\mathfrak z\)-finiteness and moderate growth
   of \(\varphi\). With steps 3 and 4, \(\varphi\) is automorphic on
   \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\).
8. *Automorphy of \(f\).* \(f=\varphi_{\rho_{P_J}}\) is automorphic by `parameterTwistAutomorphy`
   (module `Langlands.Global.AdelicParameterTwistAutomorphy`), which uses the hypotheses on
   \(K\) for the minimal parabolic and for the Levi subgroups.

## Relation to the source

Mœglin–Waldspurger (I.2.17, pp. 37–38) assume \(f\) smooth and derive \(\mathfrak z\)-finiteness
from the Harish-Chandra homomorphism and moderate growth from the properties of heights (I.2.2,
pp. 20–21). The proof here follows that route for these two properties. It deduces smoothness
from continuity through the premise. It works with the twist \(\varphi=f\,m_{P_J}^{-\rho_{P_J}}\),
whose values on \(M_J(\mathbb A)K\) are exactly the normalized slices, and returns to \(f\) by
`parameterTwistAutomorphy`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.2 (pp. 20–21): heights. I.2.5 (p. 26): smooth functions. I.2.17
  (pp. 37–38): automorphic forms on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) and the slice
  criterion. [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
