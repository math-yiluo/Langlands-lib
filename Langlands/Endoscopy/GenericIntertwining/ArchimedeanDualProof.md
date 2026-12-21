# Dual intertwiners and determinants of archimedean presentations

`archimedeanDual` proves `ArchimedeanDualStatement`. On a scalar line the
pairing is ordinary multiplication. On the two coordinates of an induced
representation it is the sum of the two coordinate products. The action on
the inverse inducing character cancels the two coefficients of the original
action. In the odd component both vectors have their coordinates exchanged,
which preserves the sum. Invariance gives an intertwiner to the algebraic
contragredient. Both pairings are perfect by the scalar dual equivalence and
the dual of a product. Combining the intertwiners over the list, beginning
with the unique equivalence for the zero representation, gives the dual
model. Compose with the inverse dual of the original presentation and the
supplied intertwiner to obtain the desired presentation.

The determinant of the action on a scalar line is its multiplier. In the
induced coordinates $j$ takes $(z,w)$ to $(w,\chi(-1)z)$, hence the
determinant is $-\chi(-1)$. Multiplicativity of the determinant on products
recovers the product of the block determinants. Invariance under the
presentation intertwiner and `archimedeanProduct` give the result.
