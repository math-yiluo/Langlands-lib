# The Aubert face map on a finite-length support category

Fix a standard parabolic $P_K$, its opposite $Q$ for a standard cocharacter and a lift of the longest representative for $K$. Both normalized Jacquet functors here take values on the rational points of the Levi scheme $M$, using pullback from the literal Levi subgroup. For a finite-length smooth representation $A$ supported on the association class of $I$, `rationalAubertFaceApp` gives a morphism
$$
 D_M(r_Q A) \longrightarrow r_{P_K}(D_G A).
$$
It is natural in morphisms of such representations and surjective on the underlying vector spaces. This is an internal comparison for the Jacquet side of AGIKMS v3, Theorem B.2.3(5), pp. 158–159.

Put $t=|I|$. Opposite restriction preserves the rank condition by `rationalOppositeJacquet_rank`. Thus `rationalAubertFaceLeviIso` identifies the source with the terminal cokernel computed at rank $t$ on the Levi. On the ambient group, `rationalAubertIsoSharp` identifies $D_G A$ with the terminal cokernel at the same rank. For $t\le |K|$, conjugate `rationalRankFaceMap` by these two identifications. Their naturality and that of the rank comparison give the naturality square. The ambient terminal cokernel has finite length and rank $t$ by `rationalAubertRankFunctor_finite_rank`. Standard restriction preserves this rank condition, so `rationalRankFaceMap_surjective` applies and the two isomorphisms preserve surjectivity.

For $t>|K|$ use the zero morphism. The image of the Levi simple roots under the face embedding has size $|K|$. Hence `rationalAubertRank_zero_of_lt` makes the standard restriction of the ambient terminal cokernel zero. The comparison is again surjective, and the naturality square follows from composition with zero.
