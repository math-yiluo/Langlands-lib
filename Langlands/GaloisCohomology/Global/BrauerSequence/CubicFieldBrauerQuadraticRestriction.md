# Quadratic splitting of Brauer two-torsion over a cubic field

Let \(F\) be a totally complex number field and \(B\) a cubic subfield of its
separable closure. `cubicFieldBrauerQuadraticRestriction` proves that for a
Brauer class of \(B\) killed by two there is a quadratic extension \(E/F\) in the
same closure such that the class restricts to zero in every finite extension
of \(B\) in the closure that contains \(E\).

The finite support of the class maps to a finite set of places of \(F\).
`cubicPlaceQuadraticAuxiliary` gives a single quadratic field with even local
degrees above all those places after extension from \(B\). Every infinite
place of the extension is complex. The global restriction theorem
`brauerRestriction_eq_zero_of_isComplex` then kills the class.

`relativeBrauerRestriction_eq_zero_of_brauerRestriction` transports absolute
vanishing back to relative cohomology over a compatible common finite Galois
field. Inflation agrees with the map to continuous cohomology, and restriction
commutes with that comparison. Injectivity of degree-two inflation into
continuous unit cohomology over the new base forces the relative restriction
to be zero.

The first result formalizes the quadratic killing of the Brauer class over
the cubic field in the proof of Proposition 6.14(2) of Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.5: the argument is on printed
p. 333 and the proposition is stated on printed p. 334, where
Proposition 6.15(2) applies it. The second applies the Library's
unit-cohomology comparison to the finite carrier of such a class.
