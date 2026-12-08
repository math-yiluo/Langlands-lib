# Boundary injectivity for real standard adjacent exchanges

`realStandardAdjacentBoundaryInjectivity` gives an injective regular normalized value for an adjacent exchange of real unitary discrete blocks at equal real parts of the two spectral parameters. The ambient induction can have any block shape whose sizes agree with the supplied standard blocks. The result uses existence of unnormalized real presentations.

A real unitary discrete block has size one or two. The proof identifies the ordered two-block shape with the singleton shape, one of the two mixed shapes, or the real induced pair shape. Temperedness makes the intrinsic central exponents purely imaginary, so equality of the real parts of the spectral parameters is the boundary condition of each pair result. The pair value then lifts to the ambient standard model by `AdjacentIntegral.exists_injective_normalizedValue_of_pair`. This is the adjacent step in the reduction of Mœglin and Waldspurger (1989), §I.1 (2).
