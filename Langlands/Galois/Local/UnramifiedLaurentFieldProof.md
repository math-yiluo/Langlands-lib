# Extending unramified coordinates to fractions

`Langlands.LocalGalois.Separable.UnramifiedCompletion.unramifiedLaurentField`
proves `UnramifiedLaurentFieldStatement`.

It composes the isomorphism of `unramifiedLaurentDisc` with the
identification of completed unramified integers with the valuation ring of
the completed field given by `completedIntegers`. This gives a ring
isomorphism \(s:K[[X]]\to\mathcal O_L\). The equivariance in
`completedIntegers` identifies arithmetic Frobenius on the integers with
the restriction of the field automorphism \(\varphi\), so \(\varphi\) acts
on \(s(K[[X]])\) by coefficientwise arithmetic Frobenius.

The private lemma `extendDisc` does the rest. Extend \(s\) to an
isomorphism \(t:K((X))\to L\) of fraction fields. The compatibility with
the base on \(k[[X]]\) extends to \(k((X))\) by writing each element as a
quotient. The desired \(F\)-algebra isomorphism is \(e=t^{-1}\). It
preserves and reflects integrality because
`LocalField.Laurent.powerSeriesEquivIntegers` describes the valuation ring of
\(K((X))\) by power series and \(s\) describes \(\mathcal O_L\) by power
series.

Conjugating \(\varphi\) by \(e\) gives an endomorphism of \(K((X))\) that
agrees on power series with coefficientwise arithmetic Frobenius. The private
lemma `coeff_of_restriction` uses fraction field extensionality to identify
such an endomorphism with `laurentSeriesMap` for the algebra structure
given by the coefficient map, which gives the formula on every coefficient.
Applying that formula to \(\varphi^{-1}z\) and cancelling arithmetic
Frobenius proves the formula for geometric Frobenius.
