# Support matrices from two conjugate quasicuspidal data

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). For every
\(s\) let \(\widetilde{\mathrm{GL}}_s(F)\) be the cover of \(\mathrm{GL}_s(F)\) given by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, with local split data `D s` and faithful coefficient
character \(\varepsilon\). Support matrices (`IsKPSupportMatrix`) are those of the statement
module `KPJacquetInductionSupportCriterionStatement`. They come from the coordinate form of the
geometric lemma (Zelevinsky, *Induced representations of reductive p-adic groups. II*, Ann. Sci.
École Norm. Sup. 13 (1980), §1.6; Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general
linear group over a non-archimedean local field*, Represent. Theory 27 (2023), Proposition 5.7
and the coordinate version in the paragraph after it).

The module constructs a support matrix from two conjugate quasicuspidal data of a metaplectic
tensor product. This is the step of the support criterion that shows that a non-identity term of
the geometric lemma containing \(\tau\) produces a non-diagonal support matrix.

## Main theorem

`exists_isKPSupportMatrix_of_conjugateData`. Let \(B\) be a nonempty block shape of \(r\) and let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be the metaplectic tensor product of
irreducible genuine representations \(\pi_i\) of the covers of the blocks of \(B\). Let
\(S_1, S_2\) be refinements of \(B\), with flattened shapes \(C_1 = B.\mathrm{flatten}\,S_1\) and
\(C_2 = B.\mathrm{flatten}\,S_2\), and assume:

- \(X_1\) is an irreducible quasicuspidal genuine representation of the covered Levi of \(C_1\),
  and \(\iota\) is a nonzero map from \(\tau\) to the relative induction
  `refinedCoveredInductionFunctor B S₁` of \(X_1\);
- \(X_2\) is an irreducible genuine representation of the covered Levi of \(C_2\);
- \(u\) is a permutation carrying the blocks of \(C_1\) onto those of \(C_2\)
  (`CuspidalSupport.ConjugatesLevi`). It is increasing on every block of \(B\). An element
  \(g\) of the cover lies over the permutation matrix of \(u\), conjugates the covered Levi of
  \(C_1\) onto that of \(C_2\), and \({}^g X_1 \cong X_2\);
- \(v\) is a permutation carrying the blocks of \(C_1\) onto those of \(C_2\) and preserving the
  blocks of \(B\). An element \(x\) lies over its permutation matrix with the same conjugation
  property, and \({}^x X_1 \cong X_2\);
- map data with cochain \(1\) exist for every block shape of positive rank (hypothesis `hmd`).

Then there is a support matrix \(P\) of the family \(\pi\), and if \(P\) is diagonal then \(u\)
preserves the blocks of \(B\).

The matrix is the flow matrix `blockFlowMatrix B S₁ u cls` of the module
`KPSupportMatrixCombinatorics`, where \(\mathrm{cls}(k)\) is the weak equivalence class of the
factor \(\alpha_k\) of \(X_1 = (\alpha_1 \otimes \cdots)_{\omega_0}\) in the block \(k\) of
\(C_1\). Its \((i, j)\) entry is the multiset of the classes of the factors in the blocks of
\(C_1\) inside the block \(i\) of \(B\) that \(u\) sends into the block \(j\).

## Proof

1. Map data with cochain \(1\) are chosen for \(B\), for the shapes \(S_{1,i}\), and for
   \(C_1\) and \(C_2\). Since being a metaplectic tensor product does not depend on the map data
   (`isGenuineMetaplecticTensorProduct_iff_of_comparison`), \(\tau\) is the metaplectic tensor
   product of the \(\pi_i\) for the chosen data.
2. `exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction` writes \(X_1\) as a
   metaplectic tensor product of a family \(\alpha\) of irreducible genuine representations. For
   every block \(i\) of \(B\), it embeds \(\pi_i\) into the normalized induction of an
   irreducible quasicuspidal metaplectic tensor product \(Z_i\) of the members of \(\alpha\) in
   the subblocks of \(i\). Its hypotheses are supplied by
   `kpNormalizedJacquet_hasFiniteLength_of_isIrreducible` and
   `leviPreimage_isAdmissible_of_isIrreducible`.
3. The decomposition theorem `exists_isGenuineMetaplecticTensorProduct_of_isAdmissible` writes
   \(X_2\) as a metaplectic tensor product of a family \(\beta\). By
   `kpWeakClassOf_eq_of_conjugate`, applied to \((u, g)\) and to \((v, x)\), the class of
   \(\alpha_k\) equals the class of \(\beta\) at the block map of \(u\) at \(k\), and also the
   class of \(\beta\) at the block map of \(v\) at \(k\).
4. *Rows.* The row sum \(\sum_j P_{ij}\) is the multiset of the classes of the members of
   \(\alpha\) in the block \(i\) (`sum_blockFlowMatrix_row`,
   `sum_filter_flattenCoarseLabel_eq_map`). The data of step 2 witness that it is a weak cuspidal
   support of \(\pi_i\). The classes of the members `nestedRankRep` in the inner coordinates are
   matched with those of \(\alpha\) by `kpWeakClassOf_eq_of_heq`.
5. *Columns.* The column sum \(\sum_i P_{ij}\) is the multiset of the classes of the blocks of
   \(C_1\) with target label \(j\) (`sum_blockFlowMatrix_column`). Reindexing along the block
   bijection of \(u\) (`CuspidalSupport.blockEquiv`, `sum_filter_singleton_equiv`,
   `flattenTargetLabel_eq_blockMap`) turns it into the multiset of the classes of the members of
   \(\beta\) in the blocks of \(C_2\) inside the block \(j\) of \(B\). Reindexing along the block
   bijection of \(v\), which preserves coarse labels
   (`flattenCoarseLabel_blockMap_of_mem_blockWeyl`), turns that into the row sum of the row
   \(j\). So the column sum is a weak cuspidal support of \(\pi_j\) by step 4.
6. *Cuts.* For the row \(i\) and a cut after the column \(j_0\), the head
   \(\sum_{j \le j_0} P_{ij}\) has total size \(b\) by hypothesis. Since \(u\) is increasing on
   the block \(i\) and maps the blocks of \(C_1\) into blocks of \(B\), the coordinates of the
   block \(i\) that \(u\) sends into blocks at most \(j_0\) are the first \(b\) ones
   (`blockIndex_apply_index_le_iff`). Hence no block of \(S_{1,i}\) straddles \(b\), and the head
   (respectively the tail) consists of the classes of the blocks of \(S_{1,i}\) starting before
   \(b\) (respectively at or after \(b\)). `exists_cut_subquotient_of_kpNormalizedInduction`,
   applied to the embedding of \(\pi_i\) into the induction of \(Z_i\), gives the subquotient
   \((\sigma_1 \otimes \sigma_2)_{\omega'}\) of the Jacquet module of \(\pi_i\) required by the
   third condition of `IsKPSupportMatrix`.
7. *Diagonal matrices.* \(u\) maps every block of \(C_1\) into a block of \(B\), because it carries
   the blocks of \(C_1\) onto those of \(C_2\) (`CuspidalSupport.blockIndex_apply_eq_blockMap`)
   and \(C_2\) refines \(B\). So `mem_blockWeyl_of_blockFlowMatrix_diagonal` applies.
