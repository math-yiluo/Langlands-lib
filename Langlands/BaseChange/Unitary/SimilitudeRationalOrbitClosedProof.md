# Closedness via the norm-one group

`Langlands.BaseChange.Unitary.similitudeRationalOrbitClosed` proves `SimilitudeRationalOrbitClosed`.

The homeomorphism `positiveQuotientHomeomorph` gives compactness of the rational quotient of the norm-one group. Its rational subgroup is discrete and closed, and the twist preserves it. The theorem `isClosed_twistedOrbit_of_compactQuotient` therefore gives closedness of the norm-one twisted orbit through the rational point.

Write an adelic conjugator as a positive scalar times a norm-one element. The twist fixes the scalar and the scalar commutes with the rational point, so only the norm-one component affects twisted conjugation. Thus the adelic orbit is the image of the norm-one orbit under the closed inclusion of the norm-one subgroup.

At a place $v$, replace the $v$-coordinate of the adelic point $y$ by $z$ using the continuous map $z\mapsto\operatorname{ofPlace}_v(z y_v^{-1})y$. The preimage of the adelic orbit equals the local orbit. Projection gives one inclusion. For the other, insert a local conjugator at $v$ with identity components elsewhere and check all coordinates. Closedness follows by continuity.
