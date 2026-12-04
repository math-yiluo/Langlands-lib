# Cuspidal induction from a uniform covered Levi with regular central characters

The module works on the covered Levi \(\widetilde M_I\) of the uniform block shape `BlockShape.uniform m d hd` of \(\mathrm{GL}_{md}\) (\(m\) blocks of size \(d\)), for a Kazhdan–Patterson cover given by a central two-cocycle with values in the \(n\)-th roots of unity and a local splitting `D`. The canonical lifts `kpUniformPermutationLift hd σ e` of block permutations \(e \in S_m\) (module `KPUniformWeylCosets`) normalize \(\widetilde M_I\).

## Conjugation of the center

For \(g\) normalizing \(\widetilde M_I\), `conj_mem_center_kpStandardLevi` shows that \(g^{-1} z g\) is central in \(\widetilde M_I\) whenever \(z\) is. `kpUniformCenterConj` is the resulting map on the center and `kpUniformCenterConjHom` the same map as a group endomorphism. `kpUniformCenterConj_of_mem` shows that it is the identity when \(g \in \widetilde M_I\). `kpUniformCenterConj_eq_of_inv_mul_mem` shows that \(g\) and \(g'\) induce the same map when \(g^{-1} g' \in \widetilde M_I\).

## Regular central characters

`IsKPUniformRegularCharacter hd σ χ` says that a character \(\chi\) of the center of \(\widetilde M_I\) is regular: for block permutations \(e \ne e'\), the characters \(z \mapsto \chi(\dot e^{-1} z \dot e)\) and \(z \mapsto \chi(\dot e'^{-1} z \dot e')\) differ, where \(\dot e\) is the canonical lift of \(e\). `injective_centralConj_of_regular` restates this as injectivity of \(e \mapsto \chi \circ \mathrm{conj}_{\dot e}\).

`centralCharacter_conj_eq_of_iso` takes a nonzero smooth representation \(A\) of \(\widetilde M_I\) on which the center acts by \(\chi\), and \(g\) normalizing \(\widetilde M_I\) with \(A \cong A^g\), where \(A^g\) is the conjugate representation `(conjugationFunctor g hg).obj A`. It concludes \(\chi(z) = \chi(g^{-1} z g)\) for every central \(z\). The proof applies the isomorphism to a nonzero vector and compares the two scalars.

`mem_kpStandardLevi_of_conj_iso_of_regular` adds regularity of \(\chi\) and assumes that \(g\) is a Weyl associate of \(I\) to itself (`KPWeylAssociate σ I I g`). It concludes \(g \in \widetilde M_I\). By `exists_kpUniformPermutationLift_inv_mul_mem` some lift \(\dot e\) satisfies \(\dot e^{-1} g \in \widetilde M_I\). The previous lemma and regularity force \(e = 1\), and the lift of the identity permutation lies in \(\widetilde M_I\).

## Irreducible socle

`kpUniformInduction_isIrreducibleSocle_of_regular` takes an irreducible cuspidal representation \(A\) of \(\widetilde M_I\) (`IsKPStandardCuspidal`) whose central character \(\chi\) is regular. It states that the induction \(i_I(A)\) to the full cover (`kpLeviInduction`) has finite length and an irreducible socle \(V\) occurring with Jordan–Hölder multiplicity one. Finite length comes from `kpLeviCuspidalTheory`. The previous lemma supplies the hypothesis of `kpLeviJacquetInduction_multiplicity_one`: every Weyl associate \(g\) with \(A \cong A^g\) lies in \(\widetilde M_I\). Then `kpLeviInduction_socle_of_selfJacquetMultiplicityOne` gives the socle.

## Central characters of the self-Jacquet module

`central_smul_of_iso` transports a central scalar action backwards along an isomorphism of smooth representations. `conjugationFunctor_obj_central` shows that the center acts on \(A^g\) by \(\chi \circ \mathrm{conj}_g\) when it acts on \(A\) by \(\chi\).

`kpUniformSelfJacquet_centralFiltration` assumes the cuspidal geometric lemma (`KPLeviCuspidalGeometricLemmaStatement`), a cuspidal representation \(A\) with central character \(\chi\), and regularity of \(\chi\). It gives a filtration of the Jacquet module \(r_I(i_I(A))\) (`kpLeviJacquet` of `kpLeviInduction`) indexed by a bijection \(\rho\) from its \(l\) steps to \(S_m\). The \(j\)-th graded piece is isomorphic to \(A^{\dot e}\) for \(e = \rho(j)\). The center of \(\widetilde M_I\) acts on that piece by \(\chi \circ \mathrm{conj}_{\dot e}\), and these characters are pairwise distinct. The filtration comes from `kpUniformSelfJacquetFullFiltration`. Distinctness comes from regularity and injectivity of \(\rho\).
