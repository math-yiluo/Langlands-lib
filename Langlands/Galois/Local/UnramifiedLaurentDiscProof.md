# Coordinates on the completed unramified integers

`Langlands.LocalGalois.Separable.UnramifiedCompletion.unramifiedLaurentDisc`
proves `UnramifiedLaurentDiscStatement`.

The private lemma `coordinates` treats a complete discrete valuation ring
\(R\) with a ring map \(i:k[[X]]\to R\) carrying \(X\) to a uniformizer, a
ring isomorphism \(s:K\to R/\mathfrak m\) compatible with \(i\) on constants,
and an endomorphism \(\varphi\) of \(R\) fixing \(i(X)\) and acting by the
\(|k|\)-power map on residues. The map on constants gives \(R\) the prime
characteristic \(p\) of \(k\). The residue field is isomorphic to \(K\),
so it is algebraically closed, hence perfect.

Let \(d:(R/\mathfrak m)[[X]]\to R\) be the coordinates of
`Langlands.CommutativeAlgebra.perfectDisc` for the uniformizer \(i(X)\), and
let \(e\) be \(d\) after coefficientwise application of \(s\). The relative
formula of `perfectDisc`, applied to \(i\), gives
\(e(x)=i(x)\) on \(k[[X]]\). Applied to \(\varphi\circ e\), whose residues on
constants are \(s(a^{|k|})\), it gives
\(\varphi(e(x))=e(\sigma_*x)\), where \(\sigma_*\) applies arithmetic Frobenius
\(a\mapsto a^{|k|}\) of \(K\) coefficientwise.

For the theorem, \(R\) is the ring `Integers F` of completed unramified
integers of \(F=k((X))\). The valuation ring of the inertia fixed field is a
discrete valuation ring by `fixedFieldIntegersIsDVR_of_valuesFromBase` and
`fixedFieldValuesFromBase`. Its completion is a discrete valuation ring by
`Langlands.CommutativeAlgebra.DvrCompletion.isDomain_and_isDiscreteValuationRing`,
and it is adically complete by `integers_isAdicComplete`. The map \(i\) is
`LocalField.Laurent.powerSeriesEquivIntegers` followed by the inclusion of
the integers of \(F\). The parameter \(i(X)\) is irreducible because
`maximalIdeal_eq_span_uniformizer` shows that it generates the maximal ideal.
The isomorphism \(s\) extends the inverse of
`LocalField.Laurent.residueEquiv` to algebraic closures by
`IsAlgClosure.equivOfEquiv`. Arithmetic Frobenius `arithmeticFrobenius F`
fixes \(i(X)\) because it is an automorphism of algebras over the integers
of \(F\), and `residue_arithmeticFrobenius` gives its residue action with
exponent the cardinality of the residue field of \(F\), which equals \(|k|\).
