# Local conjugacy to a regular rational algebra unit

`AdelicRegularUnitConjugacy F A` states a local-to-global criterion for units in
the adelic scalar extension of a finite-dimensional algebra over a number
field. It assumes a full matrix splitting chart, a separable polynomial
annihilating the rational unit, and a commutative rational centralizer. The
hypothesis compares the two units at each archimedean and finite completion
of \(F\).

The criterion derives from the separable rational matrix orbit theorem
`adelicRationalConjugacyOrbit_eq_charpolyFiber` in
`Langlands.TraceFormula.AdelicRegularConjugacy`. The separable annihilator
makes the matrix diagonalizable over an algebraic closure. Commutativity
of the centralizer forces the diagonal entries to be distinct, since a
repeated eigenvalue gives a pair of noncommuting matrix units. The local
conjugacies then identify the characteristic polynomials in the adelic
matrix chart, where the rational matrix orbit theorem applies.
