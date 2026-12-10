# Complex simple flat values in the singleton character model

The determinant-character blocks with data \(d_i\) are irreducible
admissible and have the singleton parameters \([d_i]\). Their
compact-finite induction at \(s\) equals the compact-finite part
of the scalar complex principal series with weights \(d_i.\mathrm{weight}\)
and exponents \(s_i+d_i.\mathrm{exponent}\). The equality follows from
`inducedKFinite_complexSingletons_eq_standard` and the polar formula
for the shifted character.

For any compact-finite input at parameter zero,
`kpComplexAdjacentFlatValues` supplies the flat continuation required by
`IsKPComplexAdjacentFlatValue`. The transport `changeExponents` leaves the
compact restriction fixed, so its values form a flat family when expressed
in the shifted exponents. The proof applies `kpComplexSimpleNormalization`
to this family and translates the exponents back, reexpressing the two
Gamma arguments in terms of the effective root exponent.
