# First derivative on the two elliptic sheets

`unitaryRankOneWeightedElliptic` is the normalized orbital integral on
the elliptic sheet through \((t,0)\), multiplied by the signed
frequency \(t\). Suppose the test is Lipschitz and vanishes when the
absolute axial coordinate exceeds a fixed positive cutoff. If the
weighted integral has a derivative near zero on each punctured side
and both one-sided derivative limits exist, the derivative tends to
\(-\pi f(0,0)\) through the punctured neighborhood of zero.

On the positive side the weighted integral agrees locally with
`unitaryRankOneSheetProfile`. Its right derivative at the endpoint
equals the limit of the interior derivatives by the real
L’Hôpital rule applied to the real and imaginary parts of the
difference quotient. On the negative side axial reflection changes
the sign of the frequency. Differentiation reverses the sign again,
and reflection fixes \((0,0)\).
