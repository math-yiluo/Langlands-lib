# Cartan bases for spherical functions with a central character

The module applies the ordinary \(\mathrm{GL}_{m+1}\) Cartan decomposition
to `CoverSphericalModel`. Its basis argument gives an abstract form of
the spanning assertion in Kazhdan–Patterson, Theorem 3.3(i).

For a spherical function with a nonzero value at \(g\), project \(g\) to
\(\mathrm{GL}_{m+1}\), take its Cartan decomposition, and remove the two
integral factors by the splitting. The remaining element lies over a
uniformizer diagonal. The alternative in which an integral diagonal
conjugates this lift by a central element of nontrivial character would
force the value to vanish. Thus \(g\) lies in a double coset represented
by the lifted power lattice, with the center included.

The lattice representatives can be normalized by sorting their exponent
tuples and subtracting the last exponent from every coordinate.
Permutation conjugation comes from the integral splitting, and the model
identifies the lift of any common exponent with a central element.
To prove uniqueness, project an equality of two normalized cells. Write
the central correction downstairs as a scalar power of the uniformizer
times an integral scalar. Absorb the integral scalar into the right
integral factor. Cartan uniqueness then identifies the two projected
exponent tuples up to the common exponent, which is zero by the last
coordinate. Cancellation of the positive lattice degree identifies the
original tuples.

`CoverSphericalModel.sphericalCartanFunction` chooses the coset functions
with prescribed values on these normalized representatives. Nonzero
prescribed values give a linearly independent spanning family by the
disjoint-cell criteria in `SphericalCosetFunctions`.

## Reference

David Kazhdan and S. J. Patterson, *Towards a generalized Shimura
correspondence*, Advances in Mathematics 60 (1986), 161–234, §3,
Proposition 3.2 and Theorem 3.3(i).
