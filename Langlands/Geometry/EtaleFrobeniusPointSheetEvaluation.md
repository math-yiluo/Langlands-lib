# Evaluation on an open and closed point sheet

Let \(p\colon Y\to\operatorname{Spec}\Omega\) be the structural map of a
separated finite-type scheme, and let \(b\) be a proper rational point of
\(Y\). `pointSheetEvaluation` is the map \(Rp_!K\to b^*K\) already induced
by the unit of \(b^*\dashv Rb_!\) and the proper composition comparisons
for \(p\circ b=\mathrm{id}\). It uses the same composition and identity
isomorphisms as `pointSheetInclusion`.

If \(b\) is open, `PointSheetInclusionSplitStatement` asserts that
inclusion followed by evaluation at \(b\) is the identity.
`pointSheetInclusion_comp_evaluation` derives this from
`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_clopen` in
`WeilConjectures.TraceFormula.LocalTerm`. This compatibility identifies
the proper counit with the inverse of the open unit after transport to
\(Rb_!\). Naturality and the two adjunction triangle identities give
that the open counit followed by the proper unit is the identity on
\(Rb_! b^*K\).

`pointSheetInclusion_comp_evaluation_eq_zero` gives the corresponding
vanishing for evaluation at a proper rational point whose image is
disjoint from the open point. The pullback of the extension by zero has
zero source there by `isZero_boundedConstructibleUpperStar_obj_lowerShriek`
in the same module. Naturality moves the open counit through the proper
unit, so this pullback supplies the zero composite.
