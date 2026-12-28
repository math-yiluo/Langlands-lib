# Fourier products for adelic Lie algebra tests

`Langlands.Endoscopy.LieGlobal.TensorFourierStatement` gives the local
factors of `lieFourier` for the character `standardGlobalAdditiveCharacter`
of a number field $k$. It includes the assertion that this character,
viewed as complex valued, is continuous, nontrivial, unitary and trivial on
$k$.

Fix an invertible symmetric matrix $B$ over $k$. The point `gramPoint B`
is its diagonal image in the adelic general linear group. Use any affine
group scheme over $k$ equipped with Lie coordinates of the corresponding
dimension. For every sufficiently large finite set $S$ of finite places,
take a Schwartz function at each archimedean place, a locally constant
compactly supported function at each place in $S$, and the integral row
indicator elsewhere. The family of finite functions in the statement
has arbitrary unused values outside $S$. The restricted tensor pulled
back along `lieRow` is a Lie Schwartz–Bruhat test. At every adelic Lie
vector its transform is the product of the following factors evaluated
on the corresponding local rows.

* `realGramTransform` and `complexGramTransform` use the row transform
  with additive parameter one at $x_v B_v$, multiplied by
  $|\det B_v|_v^{1/2}$. At a complex place the normalized absolute value
  is the square of the usual modulus.
* At $v\in S$, `finiteGramTransform` uses the self-dual measure for
  $(x_v,y_v)\mapsto \psi_v(x_v B_v y_v^t)$ with the canonical finite
  component of the same global character.
* Outside $S$ the product is the indicator of `integralOutside`, which
  imposes integrality on every coordinate there.

The threshold set depends only on the field and the matrix. Invariance
under the group is unnecessary for this factorization. `AdjointPoissonStatement`
uses invariance to compare rational sums after conjugation.

This coordinate formula is derived from the normalization in Waldspurger,
*Le lemme fondamental implique le transfert* (1997), p. 154 and §10.5,
p. 216, for the Fourier comparison in §10.11, p. 230. The ordinary row
formula is `EqualSchwartzTensor.restrictedTensorFourier`. The determinant
multipliers cancel by the product formula for the rational determinant,
and outside a finite set both $B$ and $B^{-1}$ have integral entries.
