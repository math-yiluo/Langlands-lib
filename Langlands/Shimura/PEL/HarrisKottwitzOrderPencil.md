# Determinant polynomials of the integral factors

For each complex embedding of the CM field, `orderFactor` takes the corresponding component of `orderCoordinates` in a completed order chart and applies `placeInteger` entrywise. The geometric chart specifies the embedding of the completion into the algebraic closure of the local field.

`orderFactor_pencil` compares determinants of arbitrary finite linear combinations of order elements with indeterminate coefficients. After passing to the geometric field, the integral chart and the transported complex chart act on the center by the same embedding. The comparison therefore follows from `pencil_eq`.

The involution followed by transposition is multiplicative and induces the conjugate central embedding. Applying the same comparison, using invariance of the determinant under transposition, and descending by injectivity gives `orderFactor_involution`. Mapping to the residue field and evaluating proves `orderReduction_involution_det` for all coefficient tuples over the chosen residue extension.
