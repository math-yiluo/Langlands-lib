# The minimum degree of a polynomial alternating in each block

The coordinate set is a finite family of blocks of possibly unequal
sizes. A polynomial is `IsBlockAlternating` when renaming the variables by
a transposition within one block negates it.

If a monomial has equal exponents in two coordinates of that block,
the transposition fixes its exponent vector. Renaming therefore preserves
its coefficient, while alternation negates it. The coefficient is zero
over the reals. In any monomial with nonzero coefficient the exponents
are therefore distinct within each block.

For a block of size \(m\), sort the distinct natural exponents. The
exponent in position \(j\), starting with zero, is at least \(j\).
Summing the lower bounds over all blocks gives `blockVandermondeDegree`.
The total degree of a nonzero polynomial is at least the degree of any
monomial with nonzero coefficient, so an alternating polynomial of
smaller total degree is zero. This applies to lower-order polynomial
symbols that alternate in the collision blocks.

The dual statement concerns a real-linear map that changes sign under
the same variable renamings. Every monomial below the degree threshold
has a repeated exponent in some block and is fixed by that transposition.
The map vanishes on the monomial, and summing the monomials shows it
vanishes on the entire polynomial.
