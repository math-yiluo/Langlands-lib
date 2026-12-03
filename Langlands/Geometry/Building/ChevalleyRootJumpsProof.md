# The adjusted quadratic Chevalley jump formulas

`quadraticChevalleyJumps` proves `QuadraticChevalleyJumpsStatement`, the
type R2 formulas of Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Fact 6.5.1, printed p. 230 (PDF p. 261). The statement module
`ChevalleyRootJumps` records the source fingerprint and depth conventions.

Positive rescaling by the inverse of the upper value step produces
integral values. The trace-one maximum for that rescaling is also a
maximum for the original valuation, and its value is `mu` by the
supremum characterization.

The representative with second coordinate \(x\bar{x}t\), for a maximal
trace-one scalar \(t\), gives the maximum in the coset with nonzero first
coordinate \(x\). Its unadjusted depth is \(\omega(x)+\mu/2\). Hence the
adjusted quotient jumps give the upper value lattice.

For index one, the proof multiplies a nonzero trace-zero element by base
scalars to realize every element of the common value lattice. Translating
this lattice by \(-\mu\) preserves it. For index two it makes the base
value group integral by rescaling. The existing trace-zero parity and
realization lemmas show that the adjusted central values in this
normalization are the half-integers of the form \(n+1/2\). Transporting
back gives the odd multiples of the upper step.

For a finite full-root depth, the valuation of the second coordinate
and the shift parameter \(\mu\) lie in the upper lattice. Thus every
adjusted full-root depth is an integral multiple of half its step.
Central parameters realize every such multiple at index one. At index
two, maximizing quotient representatives realize the even multiples
and central parameters realize the odd multiples.
