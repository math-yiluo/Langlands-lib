# The bottom coefficient of a compact highest weight tensor

`tensorWeightCoordinate` expands a tensor in a basis of its right factor and
returns the coefficient of a specified basis vector. Suppose the first factor
has lowest compact highest weight \(\nu_0\) and the second has a one-dimensional
bottom weight space of weight \(\eta_0\). Under the positive-root shift
conditions of `HasLowestCompactCartanHighestWeight` and
`HasPositiveRootShiftWeights`, the bottom coefficient maps the tensor's compact
highest weight space of weight \(\nu_0+\eta_0\) into the first factor's highest
weight space of weight \(\nu_0\). This map is injective because the first
nonzero coefficient along a chamber direction must occur at \(\eta_0\).

A Cartan weight-preserving operator of the right factor acts on the bottom
coefficient by its scalar on the bottom line. In a weight basis containing a
generator of that line, the other weight spaces contribute zero to its
coordinate. This permits evaluation of the factor operators in the tensor
Casimir identity (12.62) of Knapp, *Representation Theory of Semisimple
Groups* (1986), p. 464.
