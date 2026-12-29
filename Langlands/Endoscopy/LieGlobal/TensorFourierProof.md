# Factoring the transform for a rational pairing

`Langlands.Endoscopy.LieGlobal.tensorFourier` proves
`TensorFourierStatement`. Triviality of the standard character on the
diagonal, its continuity, nontriviality and unit norm give the character
hypotheses of Lie Poisson summation.

Enlarge the finite additive support by the places where the Gram matrix
fails to be in the integral general linear group. For any further
enlargement $S$, the matrix and its inverse preserve integral rows outside
$S$. Thus the indicator in the ordinary row transform has the same value
at $xB$ and at $x$. Projection to each completion commutes with row
multiplication, by the entry formula for a matrix product.

Apply `EqualSchwartzTensor.restrictedTensorFourier` at $xB$, using the
standard character's archimedean parameters $1$ and the self-dual measures
for its finite components. At every finite place in $S$, symmetry descends
through the ring map to the completion. `padicGramFourier` therefore
identifies the local Gram transform with the ordinary transform at $x_vB_v$
times the positive square root of the normalized absolute determinant.
The archimedean factors have the same form by definition.

`DeterminantProducts.detNorm_product` computes the product of the normalized
absolute determinants over the archimedean places and $S$. It is one by
`Unfolding.detNorm_rational`. Nonnegativity lets us take the square root
of this equality and cancel all the factors simultaneously. Finally,
pullback by the Lie coordinate equivalence transports the result and the
Schwartz–Bruhat membership of the restricted tensor.
