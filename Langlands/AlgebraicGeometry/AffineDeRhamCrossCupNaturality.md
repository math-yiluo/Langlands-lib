# Corrected pullback of cross cup products on refinements of product covers

Let \(I\subset R\) be an ideal with \(I^2=0\). Take two products
\(P=X\times_R Y\) and \(P'=X'\times_R Y'\) of smooth separated schemes over
\(R\), each with the product affine cover \(W\) (resp. \(W'\)) of finite
affine covers \(U,V\) (resp. \(U',V'\)) of the factors. Write
\(\kappa\colon H^1_{\mathrm{dR}}(X/R)_U\otimes_R H^1_{\mathrm{dR}}(Y/R)_V\to
H^2_{\mathrm{dR}}(P/R)_W\) for the cross cup product `crossCupH1`, and
\(\kappa'\) for the one on \(P'\). Let \(V_1\) and \(V_1'\) be finite affine
refinements of \(W\) and \(W'\), with refinement maps \(\rho\) and \(\rho'\).

`refinedFirstPullback` and `refinedSecondPullback` are the pullbacks of
degree-one classes along the two projections, followed by refinement to
\(V_1\) (or \(V_1'\)).

## Cross cup products

`crossCupH1_refinement_corrected` takes a local pullback system \(L\) from
\(V_1'\) to \(V_1\) and linear maps
\(f_X\colon H^1(X)_U\to H^1(X')_{U'}\) and
\(f_Y\colon H^1(Y)_V\to H^1(Y')_{V'}\). Suppose that the corrected
pullback of \(L\), applied after the refined projection pullbacks on \(P\),
equals the refined projection pullbacks on \(P'\) applied after \(f_X\) and
\(f_Y\). Then, in degree-two total cochains on \(V_1'\) modulo total
boundaries, the refinement of \(\kappa'\big((f_X\otimes f_Y)t\big)\) equals
the corrected degree-two pullback of the refinement of \(\kappa(t)\), for
every tensor \(t\).

Both sides are linear in \(t\), so it suffices to treat pure tensors
\(x\otimes y\). There \(\kappa\) is a cup product of two pulled back classes
(`crossCupH1_tmul`). Refinement is the corrected pullback of the local
pullback system of the identity morphism
(`h2ToDegreeTwoQuotient_refinementH2`), and its degree-one map is ordinary
refinement (`ofMorphism_pullbackH1_eq_schemePullbackH1`). Corrected
pullbacks commute with cup products (`LocalPullbacks.cupH1_corrected`). The
hypotheses then identify the two pairs of factors of the cups.

## First Chern classes

`exists_firstChernClass_crossCupH1_of_reduction` transports the following
property of a tensor \(t\) from \(P\) to \(P'\): for some finite affine
refinement \(V_1\) of \(W\) and frames \(e\) of a line bundle \(\mathcal L\)
on \(V_1\), the refinement of \(\kappa(t)\) is the first Chern class of
\(\mathcal L\). Its inputs are:

- a morphism \(n\colon P'_0\to P_0\) of the square-zero reductions over
  \(R/I\);
- an isomorphism between the pullback of a line bundle \(\mathcal L'\) on
  \(P'\) to \(P'_0\) and the pullback of \(\mathcal L\) along \(n\) followed by
  \(P_0\to P\);
- the hypothesis that, for all compatible refinements, the corrected
  pullback of \(n\) (`reducedSchemePullbackH1`) intertwines the refined
  projection pullbacks with \(f_X\) and \(f_Y\).

If \(P'\) is quasi-compact, then \((f_X\otimes f_Y)t\) has the same property
for \(\mathcal L'\) on a suitable refinement \(V_1'\) of \(W'\).

The refinement \(V_1'\) is chosen compatible with \(n\) and \(V_1\)
(`nonempty_reducedChartRefinement`) and then refined to trivialize
\(\mathcal L'\) (`exists_trivializingRefinement`). By the first statement,
the refinement of \(\kappa'\big((f_X\otimes f_Y)t\big)\) is the corrected
pullback of the first Chern cocycle class of \(\mathcal L\). By
`degreeTwoQuotientPullback_firstChern_of_pullbackIso`, that is the first
Chern cocycle class of \(\mathcal L'\). The injectivity of
`h2ToDegreeTwoQuotient` returns the statement to \(H^2\).

`RefinesToFirstChern.crossCupH1_of_reduction` restates this with the
predicate `RefinesToFirstChern`.

## Refinement

`productAffineCover_refine` records that products of refinements of \(U\) and
\(V\) refine the product cover. `refinementH2_crossCupH1` states that refining
\(\kappa(t)\) to the product of refinements \(U_2\) of \(U\) and \(V_2\) of
\(V\) gives the cross cup product on \(U_2\times V_2\) of the tensor of the two
degree-one refinements applied to \(t\). This is the case of
`crossCupH1_refinement_corrected` where the local pullback system is that of the
identity morphism (zero ideal). The degree-one hypotheses compare composites
of ordinary pullbacks with equal composite morphisms and chart assignments
(`schemePullbackH1_comp`, `schemePullbackH1_congr`).
