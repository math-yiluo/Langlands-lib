# The spherical unit in split similitude coordinates

The upper action preserves the hyperspecial group since it acts on both split
factors by an automorphism preserving the coefficient integer ring. Scalar
extension reflects hyperspecial membership since the scalar map reflects
integrality of all entries of a matrix and its inverse, and of the multiplier
and its inverse. The ordered norm therefore preserves the torus level.
`UnramifiedSimilitudeDatum.pullbackUnramifiedCharacter` uses this to pull back
unramified characters.

In the split coordinates, the general linear factors of the torus and radical
are diagonal and upper unipotent, respectively. If the product of a torus
element and a radical element is hyperspecial, the diagonals of its general
linear factor and of its inverse give the corresponding diagonals of the torus
element. The radical has multiplier one, so the torus element is hyperspecial,
and subgroup closure then places the radical element in the hyperspecial group.

On the torus level, conjugation preserves the radical level. Its Haar scaling
factor is one since the radical level has volume one. The inner Satake integral
of the hyperspecial indicator is the torus-level indicator. The outer integral
is one for every unramified character since both the character and the modulus
are one on that subgroup. `UnramifiedSimilitudeDatum.isUnitNormPair_of_split`
applies this computation on both sides.
