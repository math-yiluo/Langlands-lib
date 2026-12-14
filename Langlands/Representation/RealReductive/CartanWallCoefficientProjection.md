# Exact coefficients of a Cartan expansion translated onto a wall

Let $b$ be a Cartan point and $b\exp x$ a regular translate. The numerator germ there is expressed in coordinates based at $b$. Assume a finite-dimensional tensor factor with a Cartan weight basis and a local tensor character derivative whose central element is one on the desired parameter and zero on the other relevant central characters.

`basedCartanExpansion_of_tensorProjection` gives the projected expansion with weights obtained by adding tensor weights to the original rates. Each selected coefficient is the original coefficient times the diagonal entry of the tensor action **at the base point**. The base point itself can be singular.

The proof uses `HasBasedCartanExpansion.forward` to move to the regular point and the projection theorem of `RegularCartanNumeratorProjection` there. Moving back by `HasCartanSliceNumerator.based` cancels the half-sum and original exponential factors. The extra exponential from the tensor weight cancels the one from the change in the tensor diagonal entry.

For Weyl-indexed rates and a unique wall shift, `wallShiftFactor` is the diagonal entry indexed by the unique selected tensor weight for the inverse Weyl action. `basedCartanExpansion_of_uniqueWallShift` sums over the tensor index first. Only the selected term remains, and its exponent is the corresponding translate of the target parameter. The resulting formula keeps every Weyl index, allowing repeated target rates. It makes no claim that the projected trace is realized by a unitary representation.
