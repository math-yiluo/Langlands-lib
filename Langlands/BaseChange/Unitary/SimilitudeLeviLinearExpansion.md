# Spherical tests of the leading linear blocks

Fix a component of the base coefficient algebra, assumed to be a field. For a block of size $k=r+1$, `baseLeadingTest` is the spherical double coset test at the representative evaluated in that component. `cycleLeadingTests` takes the analogous tests at the successive cyclic coordinates of the upper representative. `transferredLeadingTest` applies field base change to the ordered product of this tuple in the spherical Hecke algebra.

The integral subgroup criteria transport double coset membership along the base and upper charts. They identify the base indicator with the value of `baseLeadingTest` and the upper indicator with the pointwise product of the values of `cycleLeadingTests` on their respective factors.

`exists_leadingCharacters` represents the base Satake parameter by a tuple and raises each entry to the field degree for the upper character. The base character is trivial at the diagonal level. The ordered norm formula makes the two characters agree at related torus elements. Applying the linear block Satake integral formulas gives the base character value on `baseLeadingTest` and the product of the upper character values. The character identity for field base change identifies this product with the base character value on `transferredLeadingTest`.

For the orbital comparison, `areConcordant_transferredLeadingTest` rewrites the upper indicator as this same spherical tensor and applies `Cycle.areConcordant_sphericalTensor` with the cyclic generator of the coefficient algebra. Its conclusion uses the base field and étale integral linear Haar measures.
