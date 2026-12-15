# Proof of uniform transport of centralizer levels

`similitudeCentralizerLevelTransport` proves the two implications separately. For the forward implication take the adelic set with infinite component equal to the identity and finite part in the full product of the given levels. This set is compact by the adelic splitting and compactness of the finite product. Pull it back to the closed twisted centralizer, then map it to the other adelic group by the given isomorphism followed by inclusion. By `similitudeLevelCosets` the resulting compact set lies in the prescribed target levels at almost all places.

Fix one such place and a centralizer element integral there. Insert just its component at that place, with identity elsewhere. The twisted centralizer equation holds at the chosen place by the original equation, and at all other places by the componentwise action of the twist. This new element belongs to the compact set on the source side. Its image and the image of the original element agree at the chosen place by hypothesis. Thus the original image belongs to the target level there.

Apply the same argument to the inverse isomorphism using the reverse coordinate implication. Intersecting the two cofinite sets gives the assertion.
