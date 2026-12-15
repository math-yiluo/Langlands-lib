# Pulling Mellin parameters back to blocks

The packet profiles in `exists_integral_cuspidalDatumPacketGram` are functions of projected block heights, written in Mellin coordinates by an injective linear map $\Phi$. A shift of the original profile by the projection of $y$ therefore needs a preimage under $\Phi$.

`surjective_cuspidalDatumHeight` realizes an arbitrary height vector by choosing a scalar idele of prescribed determinant norm in each block using `OperatorDeterminantSlice.exists_scalar_determinantNorm`. Embedding the resulting Levi element in the parabolic and taking the identity compact factor gives the requested logarithms. Hence any chart containing all projected heights contains the range of `datumCentreMap`. Composing a left inverse of the chart with this projection gives a linear lift $H$ in `exists_datumHeightLift`.

`datumMellinExponent` evaluates the complex linear phase of a parameter $z$ on the images by $H$ of the standard basis vectors. Expansion in that basis shows that pairing this tuple with $y$ gives the pairing of $z$ with $Hy$. The block-rank vector maps to zero under the centre projection, and therefore under the lift by injectivity. This gives the weighted zero-sum relation in positive total rank.

Finally `compactHeightLaplace_datum_translate` translates the integration variable by $Hy$. The negative phase of the Fourier–Laplace transform supplies exactly `heightShiftCharacter y (datumMellinExponent H z)` as a factor. The calculation uses translation invariance and holds for the total Bochner integral without extra regularity hypotheses.
