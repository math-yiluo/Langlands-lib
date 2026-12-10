# Base change of the local Frobenius operator

`localOperatorBaseChangeIso` identifies the coefficient diagrams at two corresponding points in a commuting diagram of Frobenius-twisted correspondences. The two maps from the point sources agree after the specified isomorphism of the sources. The comparison first composes the inverse-image isomorphisms along the legs and the point maps. It then uses the inverse of pullback on sections along the isomorphism of point sources.

The theorem `localOperator_baseChange` expresses equality of the two composites with this comparison. It rewrites each Frobenius operator as the agreement-point operator of the twisted correspondence and uses the inverse-image base-change law for agreement points. Naturality of the pullback isomorphism on sections gives the intertwining identity after taking sections. The identity is at the level of inverse systems and therefore can be used to compare eigenvalues after taking limits.
