# A common domain for the maximal and refined reflections

`FlagTorus.Frame.Rectangle.domainComparison` constructs the comparison of
the two normalization procedures in AGIKMS, Theorem 6.5.1, p. 114. The
input evaluations of the scalar fractions use the separate initial domains
of the two standard integrals. The construction finds an open part of the
exponent line on which both integrals are available.

For either reflection a crossing strictly increases the wing label.
The real weight of the horizontal shift is the negative of that label,
so the shift is strict for every crossing. Adding the fixed exponents to
its natural multiples gives the marked exponent line at natural numbers.
`RayChamber.bottomLine` uses openness of the convergence region there.
A nonzero entire denominator can only have isolated zeros. Consequently
`LineChamber` holds, meaning the domain contains a punctured disk about
each sufficiently large natural number. `LineChamber.common` chooses a
point in the intersection of two such disks and passes to a neighborhood
of that point.

For the maximal integral, the single parameter visits the entire twist
space. This supplies a nonzero value of the scalar denominator. Changing
the target chart preserves the initial domain. For the refined integral,
`RootDenominator.bottom_near` decomposes the full compact denominator into
a unit at the mark and moving root factors. The latter are simultaneously
nonzero in a punctured neighborhood of zero by `poles_eventually_ne`.
The construction of the compact continuation makes the scalar denominator
a factor of this full denominator. Thus the argument permits a pole at
zero and needs no extra point of nonvanishing on the exponent line.

The refined root factorization, individual multiplier formulas where the
corresponding multiplier is nonzero, lattice description of the compact,
equality of orbit masses, two long images with compatible values at the
identity and regularity of the maximal map remain inputs. The comparison
does not evaluate the quotient at zero.
