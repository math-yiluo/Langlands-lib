# Matching of absolute Weyl numerators

`HasMatchingRayValues` asks for smooth functions $F,N$ agreeing with two
prescribed functions near the origin on $t>0$ and satisfying
$\partial_t F(z,0)=\partial_t N(z,0)$ for all $z$ sufficiently near zero.
`RealCartanRootTriple.HasWeylWallMatching` uses the split and inverse Cayley
Cartans at the same group element $b$, with the coroot and the compact
direction as the respective normals. Both functions are the character
multiplied by $|D|^{1/2}$ in their own coordinates.

`matching_weylWeightedValue_of_casimir` proves equality of these derivatives
for any given smooth representatives on the two open sides when the character
has a regular Casimir representative. Apply `hasRankOneRayMatching_of_casimir`
with normal variable $t=\sqrt{|q|}$. On the two rays the rank-one quadratic
form has values $t^2$ and $-t^2$. The identity
`smul_weightedSliceValue_eq_weyl` therefore gives the same positive
`rankOneWallScale` on both sides. The regularity of each open side permits
replacement of the Casimir representative by the given character. Cancel
the common constant in the resulting derivative equation.

For an irreducible unitary representation of a connected group with full
norm-one subgroup and trivial Lie split component,
`hasWeylWallMatching_of_unitary` uses the trace character with trivial split
character. `exists_smooth_weylWeightedValue_of_unitary` supplies the two smooth
representatives, and `hasRegularCasimirRepresentative_of_unitary` gives the
Casimir hypothesis. The matching identity has no eigenvalue in its conclusion.
