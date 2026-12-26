# The ambient character in descent

This module derives the character conditions in the comparison of Waldspurger, §5.4, pp. 153–155, from the original matching convention and an ambient unramified character. It uses right conjugation on twisted spaces.

`GeometricNeutral` specifies that on matching pairs the neutral subgroup is the rational part of the geometric torus part in the diagram Levi model. `at_match` rewrites this subgroup as an inverse image under the geometric inclusion. The conjugate of a matching point still matches by nonvanishing and equivariance of the coefficient. The unique geometric torus part there is the conjugate of the original one. Pulling back gives `GeometricNeutral.conjugacy`.

`InducedRegular.trivial_connected` only requires that the ambient character restrict to the character of the coefficient. Each connected subgroup in the original sum is the image of a neutral subgroup of the Levi. Its elements fix the matching point. Equivariance and nonvanishing of the coefficient then force character value one.

`CommonTwists.AmbientWeight` records this restriction, agreement of the level with the subgroup used for the group measure, and triviality both on the level and on the image of the rational points of an ambient simply connected derived cover. `on_cover` lifts any homomorphism from a simply connected group to this cover by `DiagramIntegralWeylProof.exists_coverLift`. Applying this to the composite from the simply connected cover of each centralizer to the ambient group gives `levelData` for every twist, with the original stabilizer condition supplied by `trivial_connected`.
