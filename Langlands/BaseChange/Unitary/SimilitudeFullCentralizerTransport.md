# Extending measured transport to full centralizers

`SimilitudeFullCentralizerAction` specifies the image of a full adelic centralizer element after any coefficient extension from the adeles. Every conjugator carrying the image of the ordinary point to the ordered norm must induce the specified map on centralizer elements.

`SimilitudeFullCentralizerTransport` assumes measured transport on the norm-one groups and two product identifications of full centralizers. Each identification multiplies a positive scalar by a norm-one centralizer element. The map of ambient groups carries the first positive scalar into the corresponding second scalar, and the second scalar torus is central. The reference norm-one centralizer measure is Haar.

The assertion gives a topological group isomorphism of the full centralizers with the specified action. It transports the pushforward of the product of diagonal Haar measure and the reference centralizer measure to the corresponding measure on the target. This is the extension by the identity on the common positive diagonal. Scheme-theoretic centrality ensures that the extra factor commutes with the conjugators even after changing coefficients.
