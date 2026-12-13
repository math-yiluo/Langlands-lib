# Scalar characters and segment means

This module derives numerical invariants for the ordering in `OrderedSpecialEmbeddingStatement` from scalar characters. Write \(u\) for `uniformizerUnit T`, and put \(L=\log |u|_F<0\). For a cuspidal class \(\rho\) of rank \(r\), `charOf` chooses a scalar character \(\omega_\rho\). Existence comes from `SegmentFullJacquet.exists_hasScalarCharacter`. An isomorphism transports the action to any representative of the class. The `score` is

\[
 x(\rho)=\log |\omega_\rho(u)|/r.
\]

`score_member` compares the scalar actions of the chosen representative and its determinant twist on a nonzero vector. Taking norms and logarithms gives \(x(\Delta_i)=x(\Delta_0)+iL\). Thus `score_down` gives strictly increasing scores in the reversed word `down`. Reversing the finite sum and summing the indices proves `sum_down`, with

\[
 a(\Delta)=\operatorname{mean}(\Delta)=x(\Delta_0)+(m-1)L/2,
 \qquad \sum_i x(\mathrm{down}(\Delta,i))=m a(\Delta).
\]

`head_char` proves that an actual head has a scalar character whose logarithm at \(u\), divided by \(mr\), is \(a(\Delta)\). The normalized induction calculation adapts `Langlands.LocalFieldData.hasScalarCharacter_normalizedProductInduced` to the induction functor here. Moving a central scalar to the left in a section gives the Levi action by covariance. The modulus is one and the tensor character is the product of those of the factors. Surjectivity transports this action to the head. The logarithm of the norm of the product is the sum of the logarithms, giving the formula.
