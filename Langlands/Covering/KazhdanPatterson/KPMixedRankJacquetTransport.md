# Cuspidal Jacquet transport between block shapes

`exists_ne_zero_induction_map_of_common_subrepresentation` uses two cuspidal
inductions from covered standard Levis. Suppose an irreducible `Y` embeds in
the first induction and also embeds in `W`, which embeds in the second
induction. Then `W` admits a nonzero map to the first induction. The inducing
root subsets may be different.

The embedding of `Y` gives a nonzero Jacquet map to the first inducing datum
by first adjointness. The Jacquet module of `W` for the first Levi has finite
length by exactness and the geometric lemma for the second induction.
`exists_surjective_kpLeviJacquet_of_injective` passes the cuspidal quotient
to the Jacquet module of `W`. First adjointness turns the quotient into
the asserted induction map.

`HasKPRefinedJacquetConjugate` records a refinement of the coarse inducing
shape and a lift of a minimal representative conjugating the cuspidal datum
to a quotient on the refined covered Levi. The quotient is irreducible and
quasicuspidal. The data include the permutation's conjugacy of linear Levis
and an isomorphism identifying the covered representations.
`exists_refinedJacquet_conjugate_of_induced_map` proves this predicate when
there is a nonzero map from the induction of an irreducible genuine
representation `A` to the induction of an irreducible genuine quasicuspidal
representation `τ`. The Lean proof applies
`exists_kpLeviJacquet_map_ne_zero_of_induced_map` to the root subsets. The
surviving representative sends each cuspidal block into a coarse block.
The inclusion of the resulting cuts gives the refinement. The covered
Levi isomorphisms transport both the conjugated datum and the nonzero
Jacquet map to the refined shape.

The two results implement ingredients of the Jacquet word argument of
Mínguez and Sécherre, *Représentations banales de GL(m,D)*, §5.5.
They use the covered cuspidal Jacquet and metaplectic tensor product
setting of Kaplan, Lapid, and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, §5.
