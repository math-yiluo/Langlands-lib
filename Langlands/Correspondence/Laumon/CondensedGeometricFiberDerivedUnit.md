# The derived unit of condensed geometric-fibre descent

This module states `Langlands.Henniart.Laumon.CondensedGeometricFiberDerivedUnitStatement` and
proves `Langlands.Henniart.Laumon.weilRealizationFullyFaithful_of_condensedDerivedUnit`: the
statement implies `WeilRealizationFullyFaithfulStatement`
(`Langlands/Correspondence/Laumon/WeilRealizationLifting.lean`), full faithfulness of
`weilRealization k ℓ X`. The module does not prove the statement.

## The statement

Fix a finite field \(k\), a prime \(\ell \ne \operatorname{char} k\), and an object `X` of
`Over (Spec k)` whose structure morphism is locally of finite type, quasi-compact and separated;
write \(X_0\) for `X.left`, \(\Lambda\) for `Profinite.padicAlgClRingObj ℓ` (the condensed ring
of \(\overline{\mathbb Q}_\ell\)), and \(p : \overline X \to X_0\) for the projection of the
geometric fibre. Condensed geometric-fibre descent is the functor

\[ J_0 = \texttt{geometricFiberWeilLowerStar}\ \Lambda\ \texttt{X.hom} \]

of weil-conjectures (`WeilConjectures/WeilSheaf/CondensedModelWeil.lean`), from condensed
\(\Lambda\)-modules on the pro-étale site of \(X_0\) to the category
`Endofunctor.IsoAlgebra (lowerStar Λ Fr⁻¹)` of pairs \((M, \varphi)\) of a condensed
\(\Lambda\)-module \(M\) on \(\overline X\) and an isomorphism
\(\varphi : (\mathrm{Fr}^{-1})_* M \cong M\), where \(\mathrm{Fr}\) is the geometric Galois
Frobenius automorphism of \(\overline X\). It sends \(N\) to \(p^* N\) with the structure
isomorphism coming from \(p \circ \mathrm{Fr} = p\) (`Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberProj`). Let \(J\) be the functor
`J₀.mapDerivedCategory` that \(J_0\), which is exact, induces on unbounded derived categories.

The statement asserts: there are an additive functor \(G\) and an adjunction
\(J_0 \dashv G\) such that, for the adjunction \(J \dashv RG\) of
`Adjunction.mapDerivedCategoryRightDerivedAdjunction` (weil-conjectures,
`WeilConjectures/CategoryTheory/DerivedCategory/RightDerivedFunctor/Adjunction.lean`; \(RG\) is
the total right derived functor `G.rightDerivedFunctor`, computed with K-injective
resolutions), the unit

\[ L \longrightarrow RG(J L) \]

is an isomorphism for every arithmetic bounded constructible complex \(L\), an object of
`Dᵇc(X.left)⟦Λ⟧`.

By the Yoneda lemma, the unit is invertible at \(L\) exactly when \(J\) is bijective on
morphisms \(K \to L\) for every object \(K\) of the derived category of \(X_0\), not only the
bounded constructible ones.

## Mathematical origin

The statement is motivated by the proof of Beilinson, Bernstein and Deligne, *Faisceaux
pervers*, Proposition 5.1.2, (5.1.2.1)–(5.1.2.5), printed pp. 123–124. There, for bounded
constructible complexes \(K_0, L_0\) on \(X_0\) with pullbacks \(K, L\) to \(\overline X\),
\(\mathrm{RHom}(K_0, L_0) = R\Gamma\, Ra_*\, R\mathcal{H}om(K_0, L_0)\) is computed by the
continuous cohomology of \(\mathrm{Gal}(\bar k/k) \cong \widehat{\mathbb Z}\), which vanishes
outside degrees \(0\) and \(1\); this gives the exact sequences

\[ 0 \to \mathrm{Hom}^{i-1}(K, L)_F \to \mathrm{Hom}^i(K_0, L_0) \to \mathrm{Hom}^i(K, L)^F \to 0 . \]

This is a calculation of global Hom groups between bounded constructible complexes; BBD do not
formulate it through an adjunction.

The statement recasts the comparison as the invertibility of a unit. A right adjoint of \(J_0\)
is, for instance, the functor of Frobenius invariants of \(p_*\), sending \((M, \varphi)\) to
the kernel of \(1 - \psi\) on \(p_* M\), where \(\psi\) is \(p_* \varphi\) composed with
\(p_* M \cong p_* (\mathrm{Fr}^{-1})_* M\). For this choice one expects \(RG(J L)\) to be the
fibre of \(1 - \psi\) on \(Rp_* p^* L\), with the unit the map from \(L\) to this fibre. The
statement thus requires, as a sheaf-level premise going beyond the calculation in BBD, that
\(L\) map isomorphically to this fibre, i.e. that \(L\), \(Rp_* p^* L\) and
\(1 - \psi\) form a distinguished triangle in the condensed model. As noted above, this premise
also controls morphisms into \(L\) from arbitrary objects of the unbounded derived category,
which BBD's calculation does not address. The page gives this description of \(RG\) only as
motivation: neither the description nor the invertibility of the unit is proved or formalized in
this module.

## The proof of the reduction

`weilRealizationFullyFaithful_of_condensedDerivedUnit` takes the right adjoint \(G\), the
adjunction and the invertibility of the unit from the statement. For bounded constructible
\(K\) and \(L\), `Adjunction.map_bijective_of_isIso_unit_app` (weil-conjectures,
`WeilConjectures/Mathlib/CategoryTheory/Adjunction/FullyFaithful.lean`: if the unit of an
adjunction is invertible at \(B\), the left adjoint is bijective on morphisms with target
\(B\)), applied to the derived adjunction \(J \dashv RG\), shows that \(J\) is bijective on
morphisms from the underlying complex of \(K\) to that of \(L\). Composed with the bijection
`fullyFaithfulι.homEquiv` of the full inclusion \(A\) of `boundedConstructible`, this makes
\(J \circ A\) (`A ⋙ J` in Lean) bijective on morphisms;
`Functor.FullyFaithful.nonempty_iff_map_bijective` turns this into a fully faithful structure on
\(J \circ A\), and
`weilRealizationFullyFaithfulOfCondensed`
(`Langlands/Correspondence/Laumon/WeilRealizationCondensedLifting.lean`) transfers it to
`weilRealization k ℓ X`, which is therefore full and faithful.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
