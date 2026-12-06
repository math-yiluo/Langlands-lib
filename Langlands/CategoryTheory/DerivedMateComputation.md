# Computing derived mates on cochain complexes

`counit_comp_rightDerivedFunctorUnitQ` transposes the right-derived computation
unit on a complex. The derived counit formula on the homotopy category gives
the result after the comparison between the two cochain-to-derived functors.

`computesExchange_mate` proves the compatibility of the right mates of a
cochain square and its derived square with the two right-derived computation
units. Transposition along the second derived adjunction reduces the equation
to the computation of the two derived counits and the given left-adjoint
square. At the cochain level the transpose of the mate is the original
square followed by the counit, checked degree by degree. This argument allows
arbitrary cochain complexes on both sides.

`computesExchange_derivedUnitExchangeSnd` pastes this mate computation with
the two pullback comparisons. It uses `nearbyUnitOnComplexes_eq_paste`
to identify the resulting computation maps with those for the composite
defining the second vertex.
