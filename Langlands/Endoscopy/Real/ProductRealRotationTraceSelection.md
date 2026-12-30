# Chart independence of the twisted elliptic entry

For a tuple of nonnegative integral weights vanishing on the distinguished pair and a fixed assignment of signs, `regularEntry` gives a scalar on the full orthogonal group. On elements realized in a signed chart at a simple compact coordinate it equals `twistedEntry` computed in **any** such chart. It vanishes elsewhere. `regularEntry_conjugate` gives invariance under the full orthogonal group. The construction concerns a finite character sum and makes no identification with a distribution character.

`RegularCoordinates` records the signs, compact coordinates, existence of compatible real and complex charts realizing the point, and simplicity of the spectrum. The proof of `regularEntry_eq` eliminates the auxiliary choice `selectedCoordinates` as follows.

1. `realEllipticOrbit` produces a signed order matching the ordinary coordinates of two real conjugate elements and transporting their plane signs. Applied to the identity conjugator, this compares any two chart descriptions of one element.
2. Reindex the finite sum defining `twistedEntry` by left composition with this order. This is a bijection by reversal and right division of signed orders. `pullSigns_compose` identifies the condition selecting the summands. `EllipticSliced.character_compose` identifies their values. Vanishing of the distinguished weight allows the distinguished circle coordinates to differ.
3. Conjugating the real chart and using `ComplexChart.transport_twisted_real` preserves the same coordinates under arbitrary full orthogonal conjugation. Applying this also to the inverse conjugator treats the complement.

These arguments use the orbit criterion for individual points. They require no assertion that every signed order is realized by a rational normalizer in one fixed chart.
