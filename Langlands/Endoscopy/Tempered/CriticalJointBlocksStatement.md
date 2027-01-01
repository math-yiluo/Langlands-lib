# The selected joint spectrum of a linear Weil restriction

Consider a Hecke stage over $F$, a normalized discrete induction datum $H$,
a parameter system $\Phi$ of positive degree $N$ over $K/F$, and a Hecke
character $\chi$ of $K$. `LinearWeilData` gives the identification with the
Weil restriction of the linear group of degree $N$, the determinant twist
and the local scalar formula `WeilSatake` in successor coordinates.

Assume the general linear Gram class statement and agreement of cuspidal
polynomials in the ranks dividing $N$, with the indicated twist. In each
joint display $J$, every label with a nonempty selected part of the main
action then agrees with a single block at almost every place. If $\Phi$
separates single blocks, every parameter of cardinality greater than one
has empty selected parts at its class, and the sum of the main terms at
that class vanishes at every radius and for every test of the given level.

This is the selected-label version of the single-block argument in
`CriticalMainBlockStatement` and `CriticalSatakeStatement`. The class for
a selected label is supplied by `HeckeJoint.family`, with the eigenvalues
specified by `HeckeJoint.satake`. Consequently no parametrization of all
spherical characters is required.
