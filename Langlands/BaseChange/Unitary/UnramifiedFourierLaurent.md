# Laurent functions on the unitary torus

These lemmas supply the function algebra for equivariant interpolation in the fixed-vector Fourier image argument. They follow from the definitions of unramified characters, Laurent rows and spherical numerators.

`weylAction` uses a representative in the level for each Weyl class to show that inverse conjugation preserves unramifiedness. Precomposition preserves unitarity, and the multiplication rule follows from the torus action. Equality of parameters reduces to equality of their characters.

`laurent` upgrades the linear span of evaluations on torus elements to a subalgebra. The product of two evaluations is evaluation on the product, and evaluation at the unit is constant one. These functions separate characters and their Weyl translates are again evaluations. Finally, the variables in `RootData.z` are evaluations at uniformizer images, so the two formulas for `factorNum` and the finite product defining `cNum` belong to this algebra.

This internal argument is part of the algebraic Fourier image reduction motivated by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, pp. 347–349.
