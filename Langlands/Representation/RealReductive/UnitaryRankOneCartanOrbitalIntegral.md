# The orbital integral on the traceless \(U(1,1)\) Cartan line

The map `unitaryRankOneCartanLine` sends \(t\) to the angular coordinates
\((t,-t)\). The real-linear map `unitaryRankOneTestMap` multiplies the
rank-one signature matrix by \(i\) and places it in each factor.
It sends \((t,0)\) to the Lie algebra point of the Cartan line and
intertwines rank-one adjoint action with matrix conjugation.

For a singleton product of signature \((1,1)\), ambient Haar measure of
trace scale one, and a continuous compactly supported test \(F\),
`unitaryLieTorusOrbitGroupIntegral_rankOneCartanLine` identifies the
group integral at \(t\ne 0\) with \((2\pi)^2\) times the normalized
rank-one fiber integral for \(F\circ\texttt{unitaryRankOneTestMap}\)
at `rankOneEllipticRepresentative t`.

The proof transports the regular reference \(\operatorname{diag}(1,-1)\)
by an element carrying \((t,0)\) to the elliptic representative. The
matrix of the representative is \(t\) times the transported matrix,
so both matrices have the same commutant. The conjugated centralizer
measure retains the regular torus mass \((2\pi)^2\).
The elliptic orbit is closed by its quadratic equation and sheet
inequality. The compact conjugator bound gives compact support of the
pulled-back test for each \(t\ne 0\), and the transporter carries this
support by a homeomorphism. The result follows from
`integral_rankOneAdjointEquiv_eq_normalized_of_singleFactor` and left
invariance of Haar measure.
