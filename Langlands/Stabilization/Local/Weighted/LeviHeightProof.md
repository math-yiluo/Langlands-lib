# Proof of the projection and parabolic height identities

`leviHeightLaws` proves the compatibility in `LeviHeightLaws` for the
twisted torsors of MW, vol. 1, II.1.6, printed p. 197, and the geometric
constant term with the measures of `ParabolicChart.constant`. It uses
`twistedHeight_val`, `twistedHeight_conj` and the surjectivity part of
`twistedHeightLaws` from the module `TwistedHeightProof`.

Additivity of the logarithmic height gives the product formula
`twistedHeight_mul` in a zero-origin chart. Restricting a character along
the twist leaves its value unchanged by the definition of a fixed
character (`twistedHeight_auto`). Restricting it along the group embedding
of the Levi gives the formula for the linear projection by
`localHeight_restrict` (`leviHeightLinear_point`). The twisted formula
`leviHeight_point` follows by multiplying by the image of the origin,
since $j(m)=i(m)z$. Two affine projections agree when they agree on point
heights, since every element of the codomain of the height chart is the
height of a rational point. Applying the twisted formula for the three
embeddings in the tower thus proves composition along a tower with
compatible embeddings.

A point in the chart's radical comes from a rational point of the
unipotent group scheme. Every restricted rational character there is
zero in the character group, hence its logarithmic height is zero
(`twistedHeight_radical`). Consequently right multiplication by a radical
element leaves the height unchanged, even with the twist on the right
action. The subsequent conjugation by $k$ preserves height by
`twistedHeight_conj`. Throughout the $U\times K$ integral the multiplier
therefore has the value at the projected Levi height. Pulling this scalar
outside the integral leaves both $\omega(k)$ and the square root of the
modulus unchanged.
