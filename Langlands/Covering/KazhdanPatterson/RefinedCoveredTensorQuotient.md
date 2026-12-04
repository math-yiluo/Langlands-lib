# Irreducible fine tensor quotients of covered relative Jacquet modules

Setting: as in `RefinedJacquetPowerTensorMap`. \(F\) is a nonarchimedean local field and \(n\) is nonzero in \(F\). The covers of \(\mathrm{GL}_s(F)\) are the cocycles \(K_s\) multiplied by the determinant twist of \(H\) at \(c\), with splitting data \(D_s\) and a faithful coefficient character \(\varepsilon\). \(B\) is a block shape of positive length, with a refinement \(S\) whose inner shapes \(S_i\) and flattened shape \(C\) have positive length. The comparison map data \(m\), \(m_i\), \(m_0\) have all cochains equal to one. The representations are genuine smooth \(\pi_i\) of the coarse block covers, \(\tau\) of the covered coarse Levi, and the family \(\alpha\) on the flattened block covers.

## Irreducible quotients with prescribed fine factors

`exists_irreducible_refinedJacquetQuotient` works with the relative Jacquet action \(J\) of \(\tau\) twisted by a character \(\chi\) of the fine Levi \(L\), where \(L\) normalizes the covered relative radical, and with the inner Jacquet actions \(J_i\) twisted by characters \(\chi_i\). It takes a morphism \(f\) from the power tensor of the \(\pi_i\) to \(\tau\) and intertwiners \(f_i\) from the inner power tensors of \(\alpha\) to the \(J_i\). Its assumptions are:

- the \(\pi_i\) and \(\tau\) are irreducible;
- \(f\) and every \(f_i\) are nonzero;
- each \(J_i\) is irreducible;
- \(\chi\) equals the product of the \(\chi_i\) at the image of every coarse determinant-power tuple, and also at the lift of every tuple in the product of the fine Levis;
- the module of \(J\) over the group algebra of \(L\) is finitely generated.

The conclusion is that \(J\) has an invariant subspace \(V\) with irreducible quotient. Moreover some intertwiner from the flat power tensor of \(\alpha\) to the restriction of this quotient along the covered flat power subgroup is nonzero at some vector.

The external tensor of the irreducible \(J_i\) is irreducible, hence nonzero. The coinvariant map of \(f\) is then nonzero. Its fine Levi translates span the relative Jacquet module, so finite generation gives an invariant subspace with irreducible quotient on which this image survives (`Clifford.exists_irreducible_quotient_of_spanning_image`). The quotient map is a nonzero intertwiner, and `exists_refinedJacquetPowerTensorMap_ne_zero` gives the map from the flat power tensor.

## The actual normalized Jacquet modules

The second part uses the actual normalizations. On the relative Jacquet module of \(\tau\) the character is `refinedCoveredJacquetCharacter`, the inverse half-modulus of the covered relative radical. In each block it is `kpBlockJacquetCharacter`, the inverse half-modulus of the radical of \(S_i\).

`exists_refinedCoveredJacquet_tensor_quotient` assumes the following:

- \(\omega\) is a character of the center of the ambient cover;
- the \(\pi_i\) are irreducible;
- \(\tau\) is a genuine metaplectic tensor product of the \(\pi_i\) with central character \(\omega\) (`IsGenuineMetaplecticTensorProduct`);
- for each \(i\), the normalized Jacquet module (`kpNormalizedJacquet`) of \(\pi_i\) along \(S_i\) is a genuine metaplectic tensor product of the members of \(\alpha\) in the \(i\)-th block, for some central character \(\omega_i\);
- the relative parabolic quotient is compact.

Under these assumptions, the normalized relative Jacquet module of \(\tau\) has an invariant subspace \(V\) whose genuine quotient on the covered fine Levi (`refinedCoveredJacquetGenuineQuotient`) is a genuine metaplectic tensor product of the flat family \(\alpha\), with the same central character \(\omega\).

The proof applies the previous theorem through several identifications:

- the coinvariant models of the inner normalized Jacquet modules;
- the identity of the relative inverse half-modulus with the product of the block ones at fine block lifts (`refinedCoveredInverseHalfCharacter_blockCoverLift`);
- finite generation of the relative Jacquet module for irreducible \(\tau\) (`refinedCoveredJacquet_finite_asModule`).

Irreducibility passes to the quotient on the fine Levi along the group equivalence. The central character passes by `refinedCoveredJacquetGenuineQuotient_center_smul`.

## Embedding in relative induction

`exists_refinedCoveredInduction_embedding` keeps the same assumptions. Let `Ind` be any right adjoint of `refinedCoveredFineJacquetFunctor` that preserves zero morphisms. Then there are a genuine smooth representation \(X\) of the covered fine Levi and an injective morphism from \(\tau\) to `Ind` of \(X\), where \(X\) is a genuine metaplectic tensor product of \(\alpha\) with central character \(\omega\). The quotient morphism from the Jacquet module onto \(X\) is nonzero, so its adjoint morphism is nonzero. Irreducibility of \(\tau\) makes it injective.

`exists_refinedCoveredInduction_tensor_embedding` gives the same conclusion for normalized relative induction `refinedCoveredInductionFunctor` with no compactness hypothesis. Compactness of the relative parabolic quotient comes from `refinedCoveredParabolicGeometry`, and the adjunction is `refinedCoveredFirstAdjunction`.

The proof of Lemma A.3 in Appendix A, written with M. Tadić, of Lapid and Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), uses this pattern for linear groups: an irreducible Jacquet quotient with prescribed factors, followed by Frobenius reciprocity. The relative Jacquet normalization follows Kaplan, Lapid and Zou, Represent. Theory 27 (2023), §5.1, and the metaplectic tensor products are those of the same paper, after Kable, Mezo and Takeda. The covered statements are derived from these sources.
