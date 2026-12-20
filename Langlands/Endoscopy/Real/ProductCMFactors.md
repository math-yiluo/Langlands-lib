# The standard representations of the two finite factors

Fix a finite place, the data of `CM.Family.coordinates`, and a choice
of local reciprocity as in `ProductFiniteModel`. Write $\eta$ for the
finite component of `Family.productDet`. `onSource` pulls a character
back to the Weil group via `artinHom` and extends it trivially over the
Deligne group.

## Separating the rows

`SIndex` consists of pairs of a symplectic row and one of its coordinates.
`OIndex` uses all the other rows, including the lines. Summation over
the subtypes gives cardinalities $N_S$ and $N_O$. Each symplectic row
contributes two, so $N_S$ is even. `enumerateS`, `enumerateEven` and
`enumerateOdd` provide the corresponding finite enumerations with the
ranks expressed using integer division by two.

`Family.sChar` and `Family.oChar` read the original character in each
slot. `Matching.sum` keeps the involution within its row and preserves
the coefficient of each coordinate. `Matching.reindex` transports the
involution along any enumeration. Thus `sMatching` has sign $-1$ and
`oMatching` has sign $+1$ by `ProductCMForms`.

## Determinants and the embedding twist

The following calculations implement the standard representation tests
of `Parameter.ConjugateDuality` with the product convention of
`ProductGlobalization`. The diagonal determinant formula `det_diagonal`
reduces the calculations to products of characters.

* Every symplectic row has determinant one. The direct sum gives
  `Family.forOddSO`, the alternating determinant-one representation of
  dimension $N_S$.
* The product on the remaining rows is $\eta$ since the product over
  all rows is $\eta$. For even $N_O$, `Family.forEvenO` gives the
  symmetric representation with that determinant. For totally real
  base fields `Family.forEvenO_discriminant` identifies the determinant
  with the pullback of the finite component of the character of the
  constructed discriminant, using `ProductCMArtin`.
* For odd $N_O$, `Family.spChar` twists every orthogonal coordinate by
  $\eta$. The form remains invariant because $\eta^2=1$, and the
  determinant becomes $\eta^{N_O}\eta=1$. This gives `Family.forSp`.
  Applying the prescribed embedding twist recovers each original
  coordinate by `Family.embed_spChar`.

These tests concern the standard representations and work with any
ordering of their coordinates. They do not construct a pinned endoscopic
datum or an automorphic representation.
