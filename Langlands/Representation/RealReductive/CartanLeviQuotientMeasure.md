# The quotient by a θ-stable Cartan subgroup in Levi, nilradical and compact coordinates

Let \(\mathfrak h\) be a θ-stable Cartan subalgebra and \(P=MAN\) a parabolic pair whose split component is \(\mathfrak a=\mathfrak h\cap\mathfrak p\). In Lean this is the hypothesis `hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype`. Let \(H\) be the Cartan subgroup of \(\mathfrak h\) in \({}^0G\) (`R.cartanSubgroup 𝔥`), \(L\) the Levi group `P.leviGroup`, and \(T\) the Cartan subgroup of the Levi Cartan subalgebra `P.leviCartan 𝔥` in \({}^0L\). This module proves the measure-theoretic part of Harish-Chandra's reduction of orbital integrals on \(H\) to the Levi factor (Wallach 1988, 7.4.8 (2), printed p. 249, where the integral over \(G/H\) is written as an integral over \(K\times{}^0M_F/T_F\times N\) "as in 7.3.7"). The two facts are that \(H=TA_0\) and that the quotient measure on \(H\backslash{}^0G\) is, up to a constant, the image of the product measure on \(T\backslash{}^0L\times N\times K\).

## Definitions

- `ParabolicPair.leviZeroInclusion`: the inclusion \({}^0L\to{}^0G\) as a group homomorphism (it factors through the Levi slice `P.leviSlice`).
- `ParabolicPair.splitSliceExp`: \(A_0\to{}^0G\), \(y\mapsto\exp y\), on the subgroup `P.splitPartSlice` of split directions whose exponentials lie in \({}^0G\).
- `ParabolicPair.nilradicalCompactMul`: \(N\times K\to{}^0G\), \((n,k)\mapsto nk\).
- `ParabolicPair.cartanLeviSplitEquiv h𝔥 hSplit`: the isomorphism of topological groups
\[
T\times A_0\;\xrightarrow{\ \sim\ }\;H,\qquad (t,y)\mapsto t\exp y .
\]
- `ParabolicPair.cartanLeviQuotientMap h𝔥 hSplit`: the map
\[
\Psi:T\backslash{}^0L\times(N\times K)\to H\backslash{}^0G,\qquad (Tm,(n,k))\mapsto H\,m\,n\,k,
\]
the map `QuotientIntegration.quotientSubgroupProductMap` of the module `QuotientCentralFactorProduct` for the inclusion of \({}^0L\) and \(k(n,k)=nk\). It is evaluated on representatives by `cartanLeviQuotientMap_mk` and is continuous (`continuous_cartanLeviQuotientMap`).

## Results

- `leviZeroInclusion_mem_cartanSubgroup_iff`: an element \(m\in{}^0L\) lies in \(T\) if and only if it lies in \(H\). Both conditions say that \(\operatorname{Ad}(m)\) fixes the Cartan subalgebra, and every element of \(\mathfrak h\) lies in the Lie algebra of \(L\) (`ParabolicPair.toLeviCartan`).
- `splitSliceExp_mem_cartanSubgroup`: \(\exp y\in H\) for \(y\in A_0\), because \(\mathfrak a\subseteq\mathfrak h\) and \(\mathfrak h\) is abelian (`RealReductiveGroup.commute_of_mem_thetaStableCartan`).
- `mem_leviSlice_of_mem_cartanSubgroup`: \(H\) lies in the Levi slice, since \(\operatorname{Ad}(h)\) fixes \(\mathfrak a\subseteq\mathfrak h\).
- `exists_eq_smul_map_cartanLeviQuotientMap`: let \(\nu\) be a measure on \(H\backslash{}^0G\) compatible (`QuotientIntegration.IsCompatible`) with Haar measures on \({}^0G\) and \(H\), right invariant on \(H\). Let \(\nu_L\) be a measure on \(T\backslash{}^0L\) compatible with Haar measures on \({}^0L\) and \(T\), right invariant on \(T\). Let \(dn\) be a Haar measure on \(N\) and \(dk\) the probability Haar measure `R.maximalCompactHaar` on \(K\). Then there is a constant \(C\in(0,\infty)\) with
\[
\nu=C\cdot\Psi_*\bigl(\nu_L\otimes(dn\otimes dk)\bigr).
\]

## Proof

The equivalence \(T\times A_0\cong H\) is the restriction of the Levi slice coordinates `ParabolicPair.leviSliceCoordinates`, \(M\times A_0\cong P.\mathrm{leviSlice}\), \((m,y)\mapsto m\exp y\), composed with `ParabolicPair.leviZeroGroupEquiv` \({}^0L\cong M\). It maps \(T\times A_0\) into \(H\) by the two membership results. For \(h\in H\) with coordinates \((m,y)\), the factor \(m=h\exp(y)^{-1}\) lies in \(H\cap{}^0L=T\). Hence the inverse coordinates map \(H\) onto \(T\times A_0\).

The measure identity is `QuotientIntegration.IsCompatible.map_quotientSubgroupProduct`, applied with \(G={}^0G\), \(M={}^0L\), \(J=T\), \(Y=A_0\) with a Haar measure \(dy\), \(a=\exp\) and \(X=N\times K\). Its hypotheses are verified as follows.

- \(\exp y\) commutes with \({}^0L\) (`ParabolicPair.commute_splitPartExp`).
- The image of \(\mu_T\otimes dy\) under \((t,y)\mapsto t\exp y\) is a Haar measure on \(H\), because the map is an isomorphism of topological groups. By uniqueness of Haar measure it equals \(c'\mu_H\) with \(c'>0\) (`haarScalarFactor`).
- The image of \(\mu_L\otimes dy\otimes dn\otimes dk\) under \((m,y,n,k)\mapsto m\exp(y)\,nk\) is a multiple \(c_0^{-1}\mu\) of the Haar measure of \({}^0G\). This is `ParabolicPair.exists_pos_eq_smul_map_inducingSliceCompactMul` for the Levi slice measure `ParabolicPair.leviSliceProductMeasure`, which is a Haar measure (`isHaarMeasure_leviSliceProductMeasure`). Its image of \(\mu_L\otimes dy\) is computed with `measurePreserving_leviSliceCoordinates`, and the product factors are reassociated with `measurePreserving_prodAssoc`.
- A normalizing function for \((H,\mu_H)\) exists by `exists_continuous_isNormalizingFunction`.

The result is \(c'\,\Psi_*(\nu_L\otimes dn\otimes dk)=c_0^{-1}\nu\), so \(C=c_0c'\).
