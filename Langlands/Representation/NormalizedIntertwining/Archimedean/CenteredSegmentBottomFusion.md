# Fusion of the lowest entry into a centered segment

`CenteredSegmentBottomFusionStatement` concerns a centered discrete-series
segment of length \(k+2\) over the real or complex field. Removing its lowest
entry leaves a segment of length \(k+1\) with center \(1/2\). The induction of
the quotient of that shortened segment at shift \(1/2\), followed by the
discrete-series block at shift \(-(k+1)/2\), surjects onto the full centered
segment quotient. The shortened quotient in the Lean statement is given at
center zero before applying its shift.

The proof applies exactness in stages to the shortening. The inner quotient
maps are the centered shortened quotient and the one-block quotient for the
discrete-series coefficient. Flattening the two refinements gives the full
decreasing fine induction. The shortened segment occupies its first \(k+1\)
positions, and the singleton occupies the last position. Adding the outer
shifts to the inner exponents gives the fine exponents of the full segment.

The two-block induction is nonzero because realization identifies it with
the image of the nonzero normalized reversal inside the two subsegments.
The kernel of the surjection onto this induction is therefore a proper
Harish-Chandra submodule of the fine induction. It lies in the largest
proper submodule, which is the kernel of the full irreducible quotient.
The quotient map descends through the two-block induction and remains
surjective.
