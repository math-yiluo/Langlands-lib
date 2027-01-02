# Proof of the common geometric correspondence

`kNorm` proves `KNormStatement`. All comparisons take place over the
algebraic closure of the reals, with rationality required of the two
points in a pair.

1. The equivalence between base-changed points and points on the
   geometric test identifies `geomPoint` with frame transfer. Transfer
   in a point's own component gives its base change. Composition of
   frame maps gives `geomPoint_comp` since the shift multiplies on the
   right after applying the comparison isomorphism.
2. In the same equivalence, the right conjugation used in a norm chart
   becomes `twistedAction` by the inverse group point. Compatibility
   of frame transport with the two group actions carries a conjugator
   to any component and back. Thus `conjugate_iff_geomPoint` identifies
   geometric conjugacy in the union with conjugacy in any chosen chart.
3. Given a matching point, `normClass` applied with the Weyl compatibility
   in the norm data gives a conjugator to every other matching point.
   Conversely, multiply the source conjugator of the match by the new
   conjugator. The torus point and target conjugator are unchanged.
   Stable invariance follows by `kStable` and symmetry of conjugacy.
4. `normTransport` and `comparison_twist` supply each new chart and its
   Weyl compatibility. Equality of twist determinants allows the same
   descended determinant, and transport preserves the relative strong
   locus. `geomPoint_comp` therefore gives the same matching test on
   the union. Evaluating in a point's own component gives `Related`.
5. On rational pairs, insert the component index into the source point,
   or extract it for the inverse. The semisimplicity and regularity proofs
   are unchanged. The restriction of matching from step 4 converts the
   remaining condition in both directions.
