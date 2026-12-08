# The adjoint discriminant on connected components

`complexAdjointMatrix` puts the complexification of the derivative of
conjugation into the basis used by `HasInnerComplexAdjoint`.
`complexAdjointLieMatrix` puts the Lie algebra adjoint action in the same
basis.

Suppose that every exponential of a real adjoint Lie algebra element
occurs as the adjoint matrix of an element of the identity component.
`exists_isHarishChandraRegular_in_connectedComponent` shows that inner
complex adjoint action then puts a regular element in each component.
Fix a representative \(a\) of the component and the index \(k\) of the
first coefficient of \(\det(T-(\operatorname{Ad}(g)-1))\) that is nonzero
at a regular element. If the component contained only singular elements,
the coefficient of \(T^k\) in
\(\det(T-(\operatorname{Ad}(a)M-1))\) would vanish on every product of real
adjoint exponentials. It is polynomial in the entries of \(M\), so
holomorphic continuation in the exponential factors extends vanishing to
products of complex adjoint exponentials. For a regular element \(b\),
innerness places \(\operatorname{Ad}(a^{-1}b)\) in this monoid, which
contradicts nonvanishing at \(b\).

`measure_zero_not_isHarishChandraRegular_of_real_adjoint_exp` combines
this componentwise existence theorem with the Haar zero-set result.
