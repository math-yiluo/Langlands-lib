# Proof of the transported orbital product

`similitudeTransportedOrbitalProduct` first applies `similitudeCentralizerBoxNormalization` to the ordinary point and the retained set. This fixes the archimedean measure before a target is specified and provides a compact archimedean set and an adelic centralizer box of positive real mass.

For a compact set in a reference local group, intersect it with the closed ordinary centralizer. Map this compact subset by the local isomorphism and then by inclusion into the target local group. The resulting set is compact and measurable. Injectivity gives its exact preimage in the reference centralizer, so the transport of measures gives equality of masses. The reference projection of an adelic centralizer element centralizes the projected reference point by multiplicativity. Thus compatibility of the local and adelic transports identifies the two membership conditions on each adelic centralizer element.

Apply this construction at infinity and at the retained finite places, using the levels for the reference finite sets. Away from those places the assumed level equivalences already give equality of membership conditions. The target box is measurable by countability of the places. Its preimage under the adelic centralizer isomorphism is the reference box, so their masses agree.

Use `similitudeAdelicBoxProduct` on the target. The product of local masses is the product for the reference box, hence equals the global mass by the initial normalization. Cancelling this positive mass proves the orbital product formula.
