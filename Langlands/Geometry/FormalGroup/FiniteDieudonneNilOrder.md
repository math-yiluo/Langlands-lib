# The order formula for nilpotent Frobenius or Verschiebung

`dualCoordinatesEquiv` identifies the convolution algebra dual to the coordinates of a finite commutative group scheme of prime power exponent with the coordinates of its Cartier dual. It is the bialgebra equivalence obtained from full faithfulness of the Hopf spectrum. Thus Cartier duality preserves coordinate dimension.

Assume affine reconstruction by primitive covectors over the perfect ground field. The resulting Cartier pairing identifies the primitive module of the dual with the torsion dual of the original module. Embedding the original into this torsion dual supplies the reverse of the length inequality in `CartierPairingBidual`. The two adjunctions at the zero fraction transfer vanishing of the nth iterate of either operator to vanishing of the nth iterate of the other operator on the dual.

When Frobenius is nilpotent, each zeroth coefficient is nilpotent by the formula for Frobenius on entries. These coefficients generate the augmentation ideal by reconstruction. Applying this argument on the dual when Verschiebung is nilpotent gives the hypothesis of `order_of_dual_nil` in `FiniteDieudonneLayerLength`. This proves that the coordinate dimension is the characteristic raised to the Witt module length. Duality then yields the same formula when Frobenius is nilpotent.
