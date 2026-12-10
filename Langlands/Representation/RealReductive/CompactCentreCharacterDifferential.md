# Differentials of connected central characters

For `CompactCentreDerivedProduct` data, `centreExp` sends an element of
the Lie centre to its exponential in the connected central torus.
`IsCentreCharacterDifferential` expresses the pullback of a torus
character along this exponential as the complex exponential of a
real-linear form.

The proof of `exists_centreCharacterDifferential` identifies the ambient
exponential of a central Lie element with its exponential in the torus.
The torus character is smooth in the torus exponential chart, so its
pullback to the Lie centre has a Fréchet derivative at zero. On each
real line the pullback is multiplicative in the addition of the real
coordinate. Translating its derivative at zero gives the differential
equation along that line. Multiplication by the exponential of the
negative linear form makes the derivative zero and gives the claimed
formula.

This is the exponential-coordinate form of the torus-character
construction in the compact-centre reduction of Borel–Wallach (2000),
II.5.1 and the proof of II.5.4, printed pp. 40–41.
