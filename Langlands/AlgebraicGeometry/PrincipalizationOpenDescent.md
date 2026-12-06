# Descent of the local conclusions of principalization

`PrincipalizationOpenDescentStatement` considers a morphism to a complex
scheme and its base change along a quasi-compact surjective local
isomorphism. It descends three properties from the base change. The source
is smooth over \(\mathbb C\), the restriction over the specified open is an
isomorphism, and the inverse image of that open has strict normal crossings
complement.

`principalization_openDescent` uses that the induced projection on sources
is again a surjective local isomorphism. Smoothness follows from its
Zariski locality on the source. For the isomorphism, pasting and cancelling
pullback squares gives the base change square on the specified open.
Faithfully flat quasi-compact descent for isomorphisms then applies.

For the boundary condition, lift a point through the source projection.
Intersect its étale coordinate chart with a neighbourhood on which the
projection is an open immersion. Transport the coordinates to the image
open using the isomorphism onto that image. The coordinate map remains
étale, and pulling back the product of the selected coordinates gives the
basic open for the original inverse image.
