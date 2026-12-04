# Characteristic polynomials and rational determinant families

For a ring homomorphism `ρ` from a rational algebra `A` to the
endomorphisms of a finite-dimensional complex space,
`rationalActionDeterminant ρ a` is the homogeneous determinant polynomial
`HodgeDeterminant.polynomial` of the family `ρ ∘ a`, computed in
`Module.finBasis`. By `eval_rationalActionDeterminant`, evaluation at
`z` gives the determinant of `∑ z_i ρ(a_i)`.

`rationalActionDeterminant_eq_map_of_charpoly` compares two such
representations `ρ` and `τ` and a ring automorphism `g` of `ℂ`. Suppose
`g` carries the characteristic polynomial of every `τ(a)` to that of `ρ(a)`.
Then `g` carries every determinant polynomial of `τ` to that of `ρ`. At an
integer point the linear combination is the image of one algebra element,
whose determinant is a signed coefficient of its characteristic polynomial,
and the integer points are an infinite grid. Conversely,
`charpoly_eq_map_of_rationalActionDeterminant` evaluates the two-element
family of the identity and `a` at `(t, −1)`, which gives the characteristic
polynomial of `a`.

`map_polynomial_of_toMatrix` changes coefficients. A ring homomorphism `σ`
sends the determinant polynomial of a family `f` in a basis `b` to that of
a family `f'` in a basis `b'` with the same index type, provided `σ`
carries each matrix entry of `f` to the corresponding entry of `f'`.

These are the two forms of the determinant condition on the complex Hodge
representation in R. E. Kottwitz, *Points on some Shimura varieties over
finite fields*, §5, printed pp. 389–390: the homogeneous polynomial of finite families,
and the characteristic polynomials of single elements.
