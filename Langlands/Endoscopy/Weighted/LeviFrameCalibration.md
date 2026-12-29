# Reference comparison on the covering Levi

This is a derived criterion for normalization in the setting of Mœglin–Waldspurger I.6.3 (13), p. 164. It compares two wall presentations for matched pinnings over the same field.

`PhaseCoordinates` expresses each scalar exponential in the coordinate with phase $z\mapsto \exp(2\pi i z)$. The distinguished period has coordinate one. `character` proves that agreement at this period implies agreement on the entire kernel under the change of coordinates. The first period has integer coordinate $n$ by `LogScalars.standard`. Both periods are consequently the $n$th powers of their respective distinguished periods, so the two character values agree.

`WallPinning.FrameCalibration` assumes a map between the reference groups respecting the coefficient actions and invariant, the phase coordinates with agreement at one period, a lattice correspondence, the geometric and dual maps on rank one generators with equivariant projections, and the two simple weight systems. The bases and covers are those of the given presentations. `common` changes the logarithm parameter in the second presentation, retaining the original pairing. `frames` restricts the first pair, using unrestricted regularity of the restricted actions. `comparison` then applies the frame comparison to the two original pairs.

`relative` identifies the two relative constants by `WallPinning.compare`. With `UnramifiedData` for the second pinning, `normalized` concludes that the first relative constant is one. Both wall presentations, the indicated calibration data and the unramified reference are hypotheses here.
