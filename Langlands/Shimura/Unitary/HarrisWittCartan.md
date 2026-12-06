# A regular Cartan element refining the Harris split element

`harrisWittCoordinates` changes the distinguished matrix to Witt
coordinates and fixes the other places and the similitude coordinate.
`harrisWittRegularElement` has diagonal entries \(-j\) in these
coordinates at each place. The regular adjoint degree of an entry in
row \(j\) and column \(l\) is \(l-j\).

`harrisWittCartan` is the centralizer of the regular element. All its
matrix coordinates are diagonal. The regular centralizer is abelian
and lies in the centralizer of the split element. Selecting entries of
each adjoint degree gives integral eigenvector decompositions of both
the whole Lie algebra and the split centralizer.

The split weights at the distinguished place decrease weakly with the
matrix index. For a regular eigenvector of positive degree, every entry
outside an equal-split-weight block at that place therefore has strictly
positive split degree. This gives
`harrisWittRegular_positive_decomposition` into a positive regular
eigenvector of the split centralizer and an element of the positive
split algebra.

`exists_harrisWittCartanCenterProjection` applies the parabolic centre
projection theorem to the regular element of the reductive Harris
matrix Lie algebra. It gives a finite algebra map to the centre of the
enveloping algebra of the Cartan, with the congruence modulo the
positive right ideal.
