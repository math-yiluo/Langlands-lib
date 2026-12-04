# Polynomial annihilation detected by an exact Jacquet quotient

`eq_zero_of_map_eq_zero_of_detecting` applies an exact functor to the range
projection and range inclusion of an intertwiner. If the transported
intertwiner is zero, exactness makes the transported image zero. An exact
functor that is nonzero on all irreducible subquotients of the source is
nonzero on each nonzero image, so the original intertwiner is zero.

`aeval_eq_zero_of_detecting_quotient` applies this result to a polynomial in
the action of a central element. The polynomial acts by an equivariant
endomorphism. If the natural quotient map commutes with the tested operators,
then it commutes with their polynomials. Surjectivity of the quotient map
shows that the transported endomorphism is zero whenever the polynomial
annihilates the quotient action.

For Jacquet restriction in stages, the quotient is the map from the
intermediate module to its finer coinvariants. A central element of the
intermediate Levi acts with trivial refinement modulus. Thus strict spectral
bounds obtained on the finer module can be used on an intermediate Jacquet
module when the finer functor detects all its irreducible subquotients.
Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*,
§2.3 and §2.8, give the exactness and cuspidal support setting for this use.
