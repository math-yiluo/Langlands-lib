# Determinant-power presentations in nested block coordinates

Setting: \(F\) is a field, \(A\) a commutative group of exponent dividing \(e\), \(H : F^\times \times F^\times \to A\) a bimultiplicative pairing and \(c\) an integer. \(B\) is a block shape of rank \(r\) with positive length, \(S\) a refinement of \(B\) whose inner shapes have positive length, and \(B.\mathrm{flatten}\,S\) the flattened shape. The block cocycles of \(B\), of each inner shape \(S_i\) and of the flattened shape are given, together with comparison map data from the block Levi cocycles (twisted by \(H\) and \(c\)) to the ambient cocycle \(\sigma\) and to the twisted coarse block cocycles. The comparison theorem assumes all comparison cochains are identically one.

The determinant-power presentation has two coordinates. Its coefficient is
the product of the factor coefficients multiplied by the Levi comparison
cochain. Its matrix is the block diagonal embedding of the factor matrices.

A blockwise determinant power has power determinant, so an inner presentation
lands in the corresponding outer power factor. For comparison cochains equal
to one, the nested presentation and the flattened presentation agree on
compatible factor coordinates. The coefficient calculation uses the product
over the dependent pair of block indices. The matrix calculation uses the
flattened Levi embedding formula.

The power-Levi inclusion used by `refinedPowerFactor` is `powerLeviPreimage_le_determinantPowerPreimage`. [Ambient central characters](AmbientCentralCharacterTwist.md)
