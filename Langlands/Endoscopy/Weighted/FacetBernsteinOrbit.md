# The orbit map on the Bernstein quotient

The theorem `bernsteinOrbit` proves `BernsteinOrbitStatement` by applying
`Transport.bernstein_orbit`, which spells out the hypotheses and conclusion.

This module combines the elementary action and coordinate calculations for the realization in Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées* (2009), §§4.3–4.4. The geometry enters `Transport.bernstein_orbit` through explicit hypotheses on the lifts, the parabolic cells and the special compact. Spanning in the quotient is also a hypothesis.

Apply each level operator to the section supported on $PK$. The inverse spherical representatives lie in the special compact and their parabolic cells cover the group. Hence the parabolic times the compact covers the group. The dominant translation eigenvector identity gives vanishing on the left ideal, with the monomial specified by the projected translation height.

The finite Weyl operators take Kronecker delta values on the inverse representatives by the double coset indicator formula and distinctness of their labels. The coordinate calculation now gives the exact kernel, uniqueness of the quotient expansion and the value of the Bernstein form. Equivariance extends equality from the representatives to all points, which yields the full image and the spherical sum. The coefficient action follows by applying the normalized integral formula to the image of a level vector. The image of the unit is the original section by construction.
