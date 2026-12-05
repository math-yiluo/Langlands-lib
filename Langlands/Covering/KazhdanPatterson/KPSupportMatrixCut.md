# Cutting a weak cuspidal support of an irreducible genuine representation

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). For
every \(s\) let \(\widetilde{\mathrm{GL}}_s(F)\) be the cover of \(\mathrm{GL}_s(F)\) given by the
cocycle `(K s).pointwiseMul (determinantTwist H c)`, with local split data `D s`. Genuine
representations are those on which the central \(n\)-th roots of unity act through the faithful
character \(\varepsilon\). The weak equivalence classes `kpWeakClassOf` and weak cuspidal supports
`IsKPWeakCuspidalSupport` are those of Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general
linear group over a non-archimedean local field*, Represent. Theory 27 (2023), §5.4.

The main theorem gives the third condition of a support matrix (`IsKPSupportMatrix`) for one row.
It cuts a weak cuspidal support of an irreducible representation at a coordinate \(b\) that no block
of the supporting Levi straddles.

## Results

- `ofPair_index_zero_val`, `blockIndex_ofPair_eq_zero_iff`, `blockIndex_ofPair_eq_one_iff`,
  `blockIndex_ofPair_eq_iff`: for the two-block shape \((b, t)\) of \(s = b + t\)
  (`BlockShape.ofPair`), a coordinate lies in the first block exactly when it is less than \(b\).
- `exists_refinement_ofPair`: a block shape \(T\) of \(s\) none of whose blocks contains
  coordinates on both sides of \(b\) is the flattening of a refinement of \((b, t)\). The proof
  compares block Weyl groups and cuts (`Geometric.blockWeyl_le_iff_cuts_subset`,
  `Aubert.exists_refinement_of_cuts_subset`).
- `leviPreimage_isAdmissible_of_isIrreducible σ D hn C`: irreducible smooth representations of the
  covered Levi of any block shape are admissible. This is
  `kpStandardLevi_isAdmissible_of_isIrreducible` for the root set of the shape.
- `kpWeakClassOf_eq_of_heq`: heterogeneously equal members of the cover family have the same weak
  equivalence class.
- `kpWeakClassOf_eq_of_isGenuineMetaplecticTensorProduct`: if \(Z\) is the metaplectic tensor
  product of two families \(\alpha\), \(\beta\) on the same block shape (for possibly different map
  data and central characters), then \(\alpha_k\) and \(\beta_k\) have the same weak equivalence
  class for every block \(k\). This is `kpWeakClassOf_eq_of_conjugate` for the identity permutation
  and the identity element, whose block map is the identity.
- `exists_genuineLevi_of_rootSubquotient`: an irreducible representation \(\sigma'\) of a covered
  standard Levi \(\widetilde M_{I'}\) that is a subquotient of the normalized Jacquet module of
  \(\pi\) and a subrepresentation of the induction from \(\widetilde M_J\), \(J \subseteq I'\), of a
  representation \(Z\) can be read on the covered Levi of the block shape of \(I'\). There it is an
  irreducible genuine representation that is a subquotient of the genuine normalized Jacquet module
  `kpNormalizedJacquet` and a subrepresentation of the relative induction
  `refinedCoveredInductionFunctor` of \(Z\). Genuineness passes to subquotients
  (`GenuineSmoothRep.property_of_subquotient`). The comparisons are
  `kpNormalizedJacquetShapeIso` and `refinedCoveredInductionKPLeviIso`.

## Main theorem

`exists_cut_subquotient_of_kpNormalizedInduction`. Let \(\pi\) be an irreducible genuine
representation of \(\widetilde{\mathrm{GL}}_s(F)\), and \(T\) a nonempty block shape of \(s\). Let
\(Z = (\gamma_1 \otimes \cdots \otimes \gamma_k)_{\omega_T}\) be an irreducible quasicuspidal
genuine representation of the covered Levi of \(T\) that is the metaplectic tensor product of
irreducible genuine representations \(\gamma_l\) of the covers of the blocks of \(T\). Assume
\(\pi\) embeds into the normalized induction `kpNormalizedInduction` of \(Z\). Let \(b + t = s\)
with \(b, t > 0\), and assume no block of \(T\) contains coordinates on both sides of \(b\).
Assume also that map data with cochain \(1\) (`NormalizedTwoCocycle.MapData`) exist for every block
shape of positive rank (hypothesis `hmd`).

Then there are irreducible genuine representations \(\sigma_1\) of \(\widetilde{\mathrm{GL}}_b(F)\)
and \(\sigma_2\) of \(\widetilde{\mathrm{GL}}_t(F)\), map data \(m\) for \((b, t)\), a central
character \(\omega\), and a subquotient \(\sigma\) of the normalized Jacquet module of \(\pi\) along
\((b, t)\) with \(\sigma = (\sigma_1 \otimes \sigma_2)_\omega\). Moreover, the multiset of the classes
\([\gamma_l]\) of the blocks of \(T\) starting before \(b\) is a weak cuspidal support of
\(\sigma_1\), and the multiset of the remaining classes is one of \(\sigma_2\). The conclusion is
stated in exactly the form of the third condition of `IsKPSupportMatrix`.

## Proof

1. By `exists_refinement_ofPair`, \(T\) is the flattening of a refinement \(S'\) of \((b, t)\).
   Let \(I'\) and \(J \subseteq I'\) be the root sets of \((b, t)\) and of \(T\), and read \(\pi\)
   and \(Z\) in the standard Levi family. `kpNormalizedInductionShapeIso` and transitivity of
   induction (`kpLeviParabolicStages`) give an embedding
   \(\pi \hookrightarrow i^{G}_{I'}\bigl(i^{I'}_{J} Z\bigr)\).
2. Frobenius reciprocity (`kpLeviFirstAdjunction`) turns it into a nonzero map
   \(r^{G}_{I'}\pi \to i^{I'}_{J} Z\). Induction preserves zero morphisms because it is exact. The
   Jacquet module has finite length (`kpLeviJacquet_hasFiniteLength_of_isIrreducible`). So
   `Classification.LeftCuspidalDerivative.exists_irreducible_of_hom_ne_zero` gives an irreducible
   subquotient \(\sigma'\) of \(r^{G}_{I'}\pi\) that is a subrepresentation of
   \(i^{I'}_{J} Z\).
3. `exists_genuineLevi_of_rootSubquotient` reads \(\sigma'\) as an irreducible genuine
   representation \(\sigma\) of the covered Levi of \((b, t)\). It is a subquotient of the genuine
   Jacquet module of \(\pi\) and embeds in the relative induction of \(Z\) along \(S'\).
4. \(\sigma\) is admissible, so the decomposition theorem
   `exists_isGenuineMetaplecticTensorProduct_of_isAdmissible` writes it as a metaplectic tensor
   product of two irreducible genuine factors. As a family on the two blocks, these factors are
   `blockPairFamily` of their two members.
5. `isKPWeakCuspidalSupport_of_refinedCoveredInduction` applies to \(\sigma\) with the coarse
   shape \((b, t)\), the refinement \(S'\) and the embedding of step 3. The finite-length hypothesis
   is `kpNormalizedJacquet_hasFiniteLength_of_isIrreducible` and the admissibility hypothesis is
   `leviPreimage_isAdmissible_of_isIrreducible`. The theorem writes \(Z\) as a metaplectic tensor
   product of a family \(\alpha\). For each of the two factors, the classes of the members of
   \(\alpha\) in its subblocks form a weak cuspidal support.
6. By `kpWeakClassOf_eq_of_isGenuineMetaplecticTensorProduct`, \([\alpha_l] = [\gamma_l]\) for
   every block \(l\) of \(T\). The multiset over the subblocks of the first block is a sum over
   the blocks of \(T\) with coarse label \(0\) (`sum_filter_flattenCoarseLabel_eq_map`). By
   `blockIndex_ofPair_eq_zero_iff`, these are the blocks whose first coordinate is less than \(b\).
   The second factor is handled the same way with `blockIndex_ofPair_eq_one_iff`.
