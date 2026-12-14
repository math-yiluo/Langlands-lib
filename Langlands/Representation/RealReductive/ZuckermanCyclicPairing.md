# Testing the exterior pairing on cyclic compact modules

This is a reduction of positivity on Zuckerman cohomology to the relative cohomologies computing compact multiplicities. It works for any exterior pairing on the diagonal action.

Pulling back the coefficient form along a Lie intertwiner gives an exterior pairing. Its value on cohomology classes agrees with pairing their images, by the coefficient map identity on homogeneous cocycles. In the compact multiplicity comparison, evaluation at a vector of the compact module is induced by the matrix coefficient map with that vector. Thus `compactPairing` on cohomology with coefficients in linear maps out of a finite compact module computes the original pairing on the two intertwiners evaluated at the chosen vector.

The compact orbit span of each vector of a Harish-Chandra pair module is finite dimensional and stable under the compact Lie algebra. The proof restricts both actions to this span and uses coordinates to place it in the universe used for representative functions. The resulting inclusion maps a cyclic vector to the given vector.

Consequently every nonzero cohomology class is obtained by evaluating a compact intertwiner at a cyclic vector. Its inverse image under the multiplicity equivalence is nonzero. `positive_of_compactPairing` therefore transfers strict positivity of the real diagonal from all the cyclic tests to the original pairing, with the same normalization scalar throughout.
