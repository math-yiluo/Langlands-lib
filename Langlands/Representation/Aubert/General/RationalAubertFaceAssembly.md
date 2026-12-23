# Assembly of the Jacquet comparison

Fix the standard parabolic $P_K$, an opposite $Q$ defined by a standard cocharacter, and a lift of the longest representative. Assume `RationalAubertExactStatement` and equality of the lengths of the two images $D_M r_Q(X)$ and $r_{P_K}D_G(X)$ for each irreducible $X$, with values on Levi scheme points. This is an internal reduction for the Jacquet formulation of AGIKMS v3, Theorem B.2.3(5), pp. 158–159.

The decomposition `rationalAubertDecomposition` projects a finite-length representation to finite-length blocks indexed by the association classes of subsets of simple roots. For each class take its chosen representative and the isomorphism `rationalAubertFaceIso` on that support. Its forward morphism is the face comparison, whose naturality applies to the projected morphisms. Both composite functors are additive. Applying `glueBlockIsos` gives `rationalAubertFaceAssembly`, a natural isomorphism on all finite-length objects.

Let $E$ denote pullback from the literal Levi to the group of scheme points. To obtain `rationalAubertJacquetIsoOfLengths`, insert the unit $1\cong E^{-1} E$ after standard restriction of the dual. Apply the inverse of the assembled isomorphism under $E^{-1}$. This yields
$$
 r_{P_K} D_G \cong (E^{-1} D_M E) r_Q
$$
on the literal Levi, where the conjugated functor is `rationalLeviAubertFunctor`.
