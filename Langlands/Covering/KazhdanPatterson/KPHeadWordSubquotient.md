# Cuspidal words of subquotients of products of segment heads

`KPGenuineSmoothRep.HasSocleSubquotient P P'` means that some genuine
irreducible $Y$ embeds in $P$ and occurs as a subquotient of $P'$. For
products of segment heads in positive rank, with the cover, segment and
tensor hypotheses of `KPMixedRankMultisegmentHeadWords`,
`KPMultisegmentOrdering.headSegmentWords_interleave_of_socle_subquotient`
shows that the concatenated descending segment words of $P$ form an
interleaving of the descending segment words of $P'$. The letters are
weak classes of cuspidal representations. Different cuspidal ranks are allowed.

The proof extends three mixed-rank transport arguments.

1. `exists_ne_zero_induction_map_of_subquotient` adapts
   `KPMixedRankJacquetTransport`. Suppose $Y$ embeds in a cuspidal induction
   and is a subquotient of $W$, which embeds in a possibly different cuspidal
   induction. Present the subquotient by $S\hookrightarrow W$ and
   $S\twoheadrightarrow Y$. Composing the surjection with the first embedding
   gives a nonzero map from $S$ into the first induction. Adjunction gives
   a nonzero Jacquet map to the first cuspidal datum. Exactness and the second
   embedding give finite length of the Jacquet module of $W$. Apply
   `exists_surjective_kpLeviJacquet_of_injective` to $S\hookrightarrow W$,
   then use adjunction again to get a nonzero map from $W$ into the first induction.
2. `exists_refinedJacquetConjugate_of_socle_subquotient` follows
   `KPMixedRankMultisegmentWords`. Pullback to the whole standard Levi
   preserves the subquotient. Transport the resulting nonzero map across the
   parabolic comparison isomorphism and apply the geometric lemma in the form
   `exists_refinedJacquet_conjugate_of_induced_map`.
3. As in `KPMixedRankMultisegmentHeadWords`, embed the two products into
   cuspidal inductions using the descending member families. Identify the
   letters of the refined Jacquet quotient using the segment head formulas.
   `isWordInterleaving_of_refinedJacquetConjugate` then gives the assertion.
