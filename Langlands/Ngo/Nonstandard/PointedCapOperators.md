# Cocharacter lifts for the two graded actions

This specializes the [cap operators](StableCapChart.md) to a [pointed action](PointedStableAction.md). It uses the component quotient description of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5.4 and Proposition 6.5.1, in the setting of the stable support argument of Theorem 7.8.3.

Let $M$ be the cocharacter lattice and $N_x$ the relations at a point. Use a reduction of the component sheaf through $M/nM$ with $n>0$. `PointedAction.IsLatticeLift` requires an endomorphism on the geometric total to act in each perverse degree as the cocharacter, transported by the geometric truncation isomorphism. `IsLatticeLift.reduced_map` identifies the resulting map with the action of its class modulo $n$.

`PointedAction.hasCapOperators` uses a component sheaf action on the ordinary top and a [translation basis](ComponentTop.md) indexed by $M/N_x$ on each fibre, with trace one on every basis vector. For each cocharacter it assumes a derived lift which induces the prescribed maps both on the perverse degrees and on the top. The lift must commute with the cap map on the complex and respect the degree-two operator on perverse cohomology.

Every element of $M/nM$ has a representative. For each element choose the lift of one such representative. The triangle of component sheaf maps gives the required formula on ordinary top cohomology, and `IsComponentTop.of_sections` gives the fibre orbit trace. The individual lifts suffice for the corrected character average to commute with the cap map by `corrected_capEnd`. Thus the alternating pairing, the ambient fibre tests and simple column tests on cap-compatible retracts realizing the trivial character give `HasCapOperators`. The hypotheses allow the chosen lifts to depend on the representatives.

`PointedAction.stableCapChart` applies the equivalence between stability for the full lattice and for the finite action. It assumes the cap model and an identification of the desired family with the restriction of the stable lattice grading. The construction of the geometric lifts, the component basis and the local cap tests is separate.
