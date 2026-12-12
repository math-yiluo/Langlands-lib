# The finite tensor identity for derived coinduction

The cohomological translation in Mœglin–Waldspurger I.7, printed pp. 629–633, uses the tensor identity with a finite-dimensional representation. `coinductionDerivedTensor` implements the identity for a derived relative right adjoint represented by a pair of complexes. The finite factor is restricted to the source pair before coinducing, and the degree is the same on both sides.

The tensor adjunction proves that tensoring with the finite factor preserves injective modules. Flatness of complex vector spaces preserves the exactness of the resolution and identifies the quotient of cycles by boundaries after tensoring. The underived coinduction tensor identity supplies the counit in each degree and commutes with the differentials.
