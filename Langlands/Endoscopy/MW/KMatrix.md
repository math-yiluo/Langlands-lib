# Common matrix endoscopic data over the reals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.11, pp. 16–17, identifies the L-group and twisted L-space of all the
components and uses the same endoscopic datum on each. `KMatrixStatement`
implements the common dual data of I.1.5 in the matrix formalism.

`RealMatrixModel` records the twisted matrix L-group, the matrix part of the
Weil section and the matrix function representing the central class. Its
`Datum` is `Data.EndoscopicDatum` for that group and function. For every
`KTriplet` there is a matrix chart with closed L-group and algebraic dual at
the specified component and a representative giving `CommonCoordinates`.
In fact every chart there and every representative of the given class give
common coordinates.

In detail, the matrix function is a continuous central cocycle. For any
transport of classes with the specified coweight formula, and any other
component and geometric pinning, one can take a pinned dual comparison $f$
and restrict the first representation along $f^{-1}$. The equality of
representations is heterogeneous since the dimension is a projection of the
chart. The central cocycle on the second component is given by precomposition
on the coweight lattice and represents the transported class. The two
`RealMatrixModel` values are equal. Consequently the same matrix endoscopic
datum can be used throughout the family, with its subgroup, twisted element,
section condition and conjugation equation unchanged. This concerns the
dual data and does not identify the sets of rational classes on different
components.
