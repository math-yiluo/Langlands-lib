# Section pullback to the limit from an étale object

`sectionsAtIdentity` identifies the Library's global sections with evaluation
at the identity object of the small étale site. For an étale object `U` over
`X` and a module sheaf `B` on `X`, `stageSections` identifies `B(U)` with
global sections of the inverse image to `U.left`. The second identification
uses the comparison of inverse image with étale restriction.

Let `p : Z ⟶ U.left` and `g = p ≫ U.hom`. The normalization in
`stageSections_pullback` identifies pullback of a section of `B(U)` via
`stageSections` and `sectionsPullbackWithCoefficients` with the following
section map. Evaluate the geometric inverse-image unit for `g` at `U` and
then restrict along the map from the identity object of `Z` to the base
change of `U` along `g`, induced by `p`. The proof uses the unit laws for
étale restriction and composition of inverse images and compares the
maps into the iterated pullback by their projections. The coefficient
isomorphism in this calculation is the composition isomorphism followed
by equality transport, as in `levelCoefficientIso`.

`liftInverseImageComparison_restrict` uses naturality and the unit law for
`liftInverseImageComparison` to identify the same map with the abelian
section pullback used by `AlgebraicGeometry.Etale.pullSection`. Thus the
comparison preserves the particular section maps in the continuity theorem.
