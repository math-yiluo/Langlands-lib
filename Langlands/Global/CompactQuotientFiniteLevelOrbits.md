# Right level orbits in a finite-level slice

Let \(G\) and \(A\) be topological groups, \(\Gamma\) a subgroup of \(G\times A\),
and \(K\) an open subgroup of \(A\). On the slice of
\(\Gamma\backslash(G\times A)\) represented by \(G\times bK\),
`finiteLevelTranslate` is right multiplication by \((a,h)\in G\times K\).
In the normalized coordinates \((g,k)\) of the slice cover, this sends
\((g,k)\) to \((ga,kh)\). Joint continuity follows from the continuous
right action on the ambient quotient.

Write \(\Delta\) for the real stabilizer defined in `CompactQuotientFiniteLevelSlice`.
The projection to \(\Delta\backslash G\) intertwines the real right actions
and is invariant under \(K\). Conversely, suppose the parameters
\((g,k)\) and \((g',k')\) project to the same point. Then \(g'g^{-1}\in\Delta\).
Lift \(g'g^{-1}\) to a pair \((g'g^{-1},u)\) in
\((1,b)^{-1}\Gamma(1,b)\cap(G\times K)\). Translating \((g,k)\) on the
right by \((1,k^{-1}u^{-1}k')\) and then on the left by this pair gives
\((g',k')\). In the ambient quotient the normalized left translation
is by the corresponding element of \(\Gamma\), so the two points lie in
one right \(K\)-orbit.

Consequently, a continuous right \(K\)-invariant function on the slice is
the pullback of a continuous function on \(\Delta\backslash G\). The
fiber computation gives the function on the quotient, and the quotient-map
property gives its continuity. The orbit and descent arguments use the
group and topology of the slice, with no measure assumptions.
