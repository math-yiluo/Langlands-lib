# Infinitesimal characters in wall coefficient translation

`wallCoefficientBlock` takes the tensor product of the upper zero Levi module
with the zero split weight space of the finite factor and selects the
generalized central block for the lower wall parameter.

`RealCartanRootTriple.isWallCoefficientTranslation_iff` removes the separate
infinitesimal character conditions from `IsWallCoefficientTranslation` when
both coefficients are irreducible discrete series and the upper coefficient
is a wall series. One still needs the equivalence from the translated
Harish-Chandra module of the upper coefficient to that of the lower one,
using the zero split weight of the finite factor.

The two character computations have different origins.

* For the upper coefficient, `exists_embedding_of_finiteIndexModel` gives
  an isometric copy of the prescribed connected discrete series inside the
  restriction to the identity component. Its parameter determines the full
  central character by
  `hasSpecifiedInfinitesimalCharacter_of_connectedDiscreteSeriesParameter`.
  Indeed, the connected character formula gives the central character for
  the positive roots of the regular parameter. On the compact Cartan this
  equals the Cartan slice character. Transport to the full group by
  `representsCartanCharacter_identityComponent` cancels the inverse change
  of Cartan variables in the parameter. The intertwiner theorem of
  `ComponentInfinitesimalCharacter` identifies the actual central action
  with this pullback.
* For the lower coefficient, an irreducible admissible representation of
  inner type has a scalar central action. The canonical Harish-Chandra space
  is nonzero by density. An equivalence from the translated block exhibits
  this space as a nonzero quotient of that block, so
  `GKModule.character_eq_of_block_quotient` identifies its scalar character
  with the one defining translation.

The reverse construction supplies the two canonical Harish-Chandra actions
with these characters and retains the given equivalence. The forward
implication just selects that equivalence.
