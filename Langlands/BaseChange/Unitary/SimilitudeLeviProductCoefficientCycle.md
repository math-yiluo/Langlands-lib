# Cyclic coefficient coordinates for the leading blocks of a standard Levi

For a field base coefficient algebra, `coefficientCoordinates` exhibits the upper coefficient product as a finite unramified étale algebra over any chosen base component \(K\). The algebra map is the given coefficient extension composed with the inverse of evaluation at \(K\). The ramification calculation uses `discreteValuation_componentExtend_of_isField`.

The supplied tensor-coordinate isomorphism identifies the upper coefficient product with \(K \otimes_F L\), where \(L\) is the cyclic multiplier algebra. The construction uses tensor commutation and evaluation of the base coefficient algebra at \(K\). It gives finite dimension over \(K\) and hence finite dimension for every component by projection.

On simple tensors the coefficient generator acts on the multiplier factor. The proof transports the cyclic degree from `cyclicAlgebraBaseChange` using this intertwining and identifies the fixed algebra by `coefficientAction_fixed`. The resulting `coefficientCycle` supplies the cycle of local fields for general linear transfer on each leading block.
