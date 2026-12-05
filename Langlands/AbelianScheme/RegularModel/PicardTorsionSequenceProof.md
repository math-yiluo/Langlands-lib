# The Picard torsion sequence of a regular model

The generic fibre is the principal open where the uniformizer of the
base is invertible. Every line bundle on this open extends to the
regular model by the extension theorem for open immersions with
factorial complementary stalks.

If a model line bundle is trivial on the generic fibre, a frame there
extends to a global section after multiplication by a power of the
uniformizer. The section has effective Cartier zero scheme supported
in the closed fibre. Its invertible sheaf is the given line bundle.
The vertical Cartier factorization identifies its class as a sum of
component divisor classes. Conversely every component divisor class
restricts to the trivial class on the generic fibre.

The complete closed-fibre divisor has trivial class. Its coefficients
are the multiplicities by the generic length formula. The class map
from vertical divisors and the actual normalized multidegree map
therefore satisfy the hypotheses of `picardTorsionSequence_of_verticalDivisors`.
It gives the exact sequence and injectivity on the torsion killed by
the specified integer, using the multiplicity-one coordinate. This
implements the vertical divisor and torsion comparisons of the
Stacks Project, *Semistable Reduction*, Lemmas 9.5, 13.2 and 13.3.
