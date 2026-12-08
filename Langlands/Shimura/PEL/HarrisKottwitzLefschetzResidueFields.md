# Residue fields of a place model and its coefficients

`placeClosedResidueAlgebra` is induced by the local geometric
residue map from the residue field of the place localization. The
geometric residue field is algebraically closed and algebraic over
the finite residue field of the completion. It is consequently
algebraic over the common prime field. Restricting that comparison
to the algebra structure from the place localization proves
`placeClosedResidue_isAlgClosure`.

The residue field of the place localization and the residue field
of a coefficient completion have the same characteristics as
their respective quotients of rings of integers. Residue
characteristic is preserved by a prime lying over another prime.
These comparisons give `coefficientResidueField_ringChar_ne` when
the coefficient place lies away from the rational place of the model.
