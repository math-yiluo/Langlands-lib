# Proof of uniform spherical action

`heckeUniformSpherical` proves `HeckeUniformSphericalStatement` for the
outside factors of the product tests used in Arthur, *The Endoscopic
Classification of Representations*, §3.5, p. 161. Assume
`HeckeOutsideHaarStatement` and fix a stage for a connected reductive group
locally of finite type with trivial central subgroup in the test data.
If no product presentation contains all infinite places and matches the
spectral levels outside its finite places, the initial exceptional set
suffices. Otherwise choose one such presentation.

The kernel of projection to its places agrees with `awayPoints` at the
corresponding finite set, since the infinite coordinates determine the
infinite component. The unit subgroup therefore agrees with the outside
subgroup defined by the spectral levels. Pull it back to `awayPoints`.
By `HeckeOutsideHaarStatement`, the unit subgroup is compact, and the
outside factor has open support given by the level conditions. The closed
embedding of `awayPoints` thus gives compactness of the pullback, and
restricting the open support to `awayPoints` gives openness. The pullback
maps onto the unit subgroup, so `AdelicLevels.ofOutside` supplies levels
for all finite sets with exactly the required local subgroups.

Adjoin to the initial set a finite exceptional set from
`OutsideAlgebra.exists_sphericalOff`. This union is independent of the
test action. For every presentation satisfying the same two conditions
whose finite places contain this union,
`SphericalOff.mono` and `OutsideAlgebra.commutative` give commutativity of
the outside algebra. Fix an inner-product-preserving test action.
Topological irreducibility gives irreducibility of the whole space as a
closed subrepresentation. If a nonzero fixed vector exists,
`exists_awayCharacter` applies by unitarity and generation by the outside
subgroup and its commuting complement. The equivalence
`hasSphericalCharacter_iff_away` translates the character into the scalar
formula for transversals. If every fixed vector is zero, the zero function
satisfies the formula. Identifying the two subgroups again for the given
presentation proves the assertion.
