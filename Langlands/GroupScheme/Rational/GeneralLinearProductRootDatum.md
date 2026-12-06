# Root datum in the product diagonal lattices

The diagonal torus of the general linear product with its scalar factor has coordinates indexed by `Option (I × Fin n)`. The root index `DiagonalRootIndex n I` specifies a matrix block and two distinct entries in that block, in order.

The construction of `diagonalRootDatum` starts with the general linear root datum on a finite labeling of all the coordinates. Choose a cocharacter that is constant within each block and takes distinct values on different blocks and the scalar coordinate. A root pairs with this cocharacter by the difference of the two values at its coordinates. The orthogonal root subsystem therefore has exactly the desired indices. Transport its character and cocharacter lattices through the integral exponent coordinates of the product diagonal torus.

The resulting pairing is the character–cocharacter pairing of the torus. The root and coroot of a pair of entries have exponent vectors given by the first coordinate vector minus the second. Reducedness follows from reducedness of the full general linear datum by injectivity of the transport, and `diagonalRootDatum_root_range` identifies the root range with the adjoint roots of the product diagonal inclusion.
