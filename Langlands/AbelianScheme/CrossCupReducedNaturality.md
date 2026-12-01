# Tensors refining to first Chern classes under reduced morphisms

Let \(R\) be a local Artinian \(\mathbb Q\)-algebra and \(I\subset R\) an ideal
with \(I^2=0\). Let \(A,B,A',B'\) be abelian schemes over \(R\), with products
\(P=A\times_R B\) and \(P'=A'\times_R B'\) (`abelianProductIsPullback`). Fix
finite affine covers \(U,V\) of \(A,B\) and \(U',V'\) of \(A',B'\), and write
\(\kappa,\kappa'\) for the cross cup products `crossCupH1` on the product
covers. For a line bundle \(\mathcal L\) on \(P\), a tensor \(t\) has the
property `RefinesToFirstChern` for \(\kappa(t)\) when \(\kappa(t)\) refines to
the first Chern class of \(\mathcal L\) on some finite trivializing refinement.

Let \(a\colon A'_0\to A_0\) and \(b\colon B'_0\to B_0\) be homomorphisms of the
reductions over \(R/I\), and let \(n\colon P'_0\to P_0\) be a morphism of the
reductions of the products over \(R/I\) compatible with \(a\) and \(b\) under
the reduced projections (`fstReduction`, `sndReduction` of module
`ProductReductionMap`). Suppose given an isomorphism between the pullback of a line
bundle \(\mathcal L'\) on \(P'\) to \(P'_0\) and the pullback of \(\mathcal L\)
along \(n\) followed by \(P_0\to P\).

- `refinedFirstPullback_reduced`, `refinedSecondPullback_reduced`: the
  degree-one hypotheses of `RefinesToFirstChern.crossCupH1_of_reduction` for the
  corrected pullbacks of \(a\) and \(b\) on compatible covers
  (`CompatibleDeRhamCharts`). Both are instances of
  `refinedProjectionPullback_reduced`, using `hom_quotient_over` (module
  `ProductReductionMap`): a homomorphism of the reductions lies over \(R/I\).
- `refinesToFirstChern_compatiblePullback`: for covers \(E_a\) of \(A'\) and
  \(E_b\) of \(B'\) compatible with \(a\) and \(b\), the tensor of the two
  corrected pullbacks sends a tensor with the property for \(\mathcal L\) to one
  with the property for \(\mathcal L'\).
- `refinesToFirstChern_refinement`: refining a tensor with the property for
  \(\mathcal L'\) along refinements of \(U'\) and \(V'\) keeps the property
  (`RefinesToFirstChern.refine`, `refinementH2_crossCupH1`).
- `tensorMap_deRhamPullbackH1_eq_of_firstChern`: if \(t\) has the property for
  \(\mathcal L\) on \((U,V)\) and \(t'\) has it for \(\mathcal L'\) on
  \((U',V')\), then the tensor of the corrected pullbacks `deRhamPullbackH1`
  of \(a\) and \(b\) sends \(t\) to \(t'\). The proof chooses refinements
  \(E_a,E_b\) of \(U',V'\) compatible with \(a,b\)
  (`nonempty_reducedChartRefinement`). On them both the transported \(t\) and
  the refined \(t'\) have the property for \(\mathcal L'\), so they agree
  (`crossCupH1_firstChern_unique`). Since `deRhamPullbackH1` followed by the
  bijective refinement is the compatible corrected pullback
  (`deRhamPullbackH1_on_refinement`), the claim follows.
