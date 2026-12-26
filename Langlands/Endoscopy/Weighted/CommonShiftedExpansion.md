# Exponentiating the shifted orbit of a common twist

`Refined.TorusData.expansion` puts the common representatives of `CommonRefinement` into the `OrbitExpansion` used for the comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, (5)–(6). Its inputs include a splitting at a single point and the torus data of `CommonShiftedDiagram`.

For a surviving twist, the shifted base point belongs to the class, so the covering property of the ordinary representatives supplies a row. The vector of this row is in the domain of the small exponential. Conjugating it back by `Refined.conjugate` and using stability of the domain proves `initial_domain`. The initial vector is the scalar extension of a rational vector and is Galois fixed. Galois equivariance of the exponential and descent of affine points now give `initialPoint` over the ground field.

`InitialSplit` requires that the exponential at the initial vector be the image of a Galois fixed element of the covering stabilizer times a shift commuting with the covering group image. For any row, `InitialSplit.point` applies the equivariance of the exponential to the same transporter as in `Refined.conjugate`. The shift commutes past the inverse transporter. The remaining conjugation is precisely conjugation of the fixed stabilizer element on the cover. The rational value on the left is the unipotent factor selected by the integral's Jordan row.

Finally the square of the covering morphisms identifies the composite through the ambient derived cover with the map used for this computation (`TorusData.covering`). This gives the base and all point identities of `OrbitExpansion`, with the projected covering Lie representatives as endpoints. Existence of the initial splitting is a separate condition.
