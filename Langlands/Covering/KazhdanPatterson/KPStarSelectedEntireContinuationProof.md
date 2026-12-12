# Entire continuation of the selected star integral

The theorem `WeilHilbertSymbol.kpStarSelectedEntireContinuation` proves
`WeilHilbertSymbol.KPStarSelectedEntireContinuationApplicationStatement`.
A covolume-one adelic Haar measure and a faithful coefficient character
give `WeilHilbertSymbol.KPStarSelectedEntireContinuationStatement` for that
measure and character. The proof treats each choice of real and complex
character presentations, including an empty inversion set.

The proof takes the seed set to consist of all infinite places. The tensor
expansion of the star average expresses its selected factor as a finite sum of
products of functions in the one-place slice spans. The selected integral uses
one additive adele for each inversion of the inverse Weyl permutation, with
integral coordinates at finite places outside the selected set. Projection to
the selected coordinates gives Lebesgue measure at real places, twice complex
Lebesgue measure at complex places and finite Haar measure normalized on the
rings of integers. This projection contributes one inverse selected-place
covolume per integration variable.

The local continuation theorem gives an entire numerator and an absolutely
convergent intertwining integral for each slice-span function on the
Eisenstein convergence set. The global numerator is the corresponding finite
sum of products of local numerators with the covolume multiplier.

On the right chamber, the selected tensor integral equals the same finite sum
formed with the local integrals. The product of local denominators can be
regrouped by inversion, then by real, complex and selected finite places. For
an inversion \((i,j)\) of the Weyl permutation, the factor uses the Hecke
character \(\chi_{ij}\) attached to the root power and the parameter
\(n(\nu_i-\nu_j)\). The real and complex factors use the reciprocal Tate
factors of the given presentations of its infinite components. At each
selected finite place the factor is one minus the Hecke Euler coefficient.
Their product is the spherical-complement denominator. This identifies the
entire numerator with the regularized selected integral on the chamber.
The local divisors are those from the Tate factors used in Kazhdan and
Patterson's *Metaplectic Forms*, §§ I.2 and I.6.
