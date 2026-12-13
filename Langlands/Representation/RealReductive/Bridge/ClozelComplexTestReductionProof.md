# The common complex test and its traces

`clozelComplexTestReduction` proves `ClozelComplexTestReductionStatement`.
The two hypotheses are the twisted Euler–Poincaré function and value
statements in universe zero.

Use `clozelComplexGroup` for the real group and complexified differential
and `clozelComplexCoefficient` for the coefficient with weight
`fun b => baseChangeWeight κ (!b)`. Obtain the Harish-Chandra module and
the restricted involution by `clozelHarishChandra`. Apply the function
hypothesis with the whole group as the neighborhood of the compact.
The result is a single `φEP` with its spectral and orbital formulas.

`unitaryEulerPoincareAssociation` supplies the coefficient sign `ε` before
any unitary Haar measure or unitary test is specified. Set

`a = ε * (-1)^(p*(n-p)) * (2^n)⁻¹` and `φ(g) = a * φEP(g)`.

The smooth ambient extension scales by `a`, compact support is preserved,
and every translate lies in the old finite-dimensional span. Continuity of
`φEP` follows from its extension in matrix coordinates.

For each irreducible unitary representation and nonzero twisted intertwiner
`A`, use `twistedIntertwinerScalar` to write `A = b • I`, where `I` is an
involution and `b ≠ 0`. Regard the given representation as a Hilbert
representation on the same space. By `clozelHarishChandra` it is admissible,
its Harish-Chandra module has finite length and `I` restricts to that module.
The function hypothesis computes the trace at `I` as the Euler–Poincaré
value `e`. The value hypothesis applied with the identity identification
of Hilbert spaces gives `e = ±2^n` for the specified infinitesimal character
and zero otherwise. By `clozelTraceScaling` the trace at `A` for `φ` is
`a * b * e`, nonzero exactly in the first case.

Finally for any unitary test satisfying the two orbital conditions, apply
the association formula with the original `φEP` and the same coefficient
involution. Its scaled complex function is exactly `φ`. This gives both
association and the elliptic twisted orbital condition, with the factors
of Clozel (1991), (3.19) and (4.15), printed pp. 118 and 125–126. For the
Lefschetz normalization compare Clozel–Labesse (1999), Appendix A, printed
pp. 120–123.
