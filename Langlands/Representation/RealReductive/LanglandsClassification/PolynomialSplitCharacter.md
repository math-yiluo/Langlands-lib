# Extracting a split character from a polynomial-valued map

The algebraic step of the exponent comparison in Borel–Wallach (2000),
IV.2.5, pp. 79–80, and IV.3.2, p. 81, is to obtain a scalar quotient
from a polynomial-valued coefficient on ordinary coinvariants.

`nilradicalPower_le_ker_of_root` shows that killing the real positive root
images suffices. The real Lie algebra elements with this property form
a real subspace containing all the positive root spaces. Their sum is the
nilradical. Extension of scalars gives the same vanishing on the complex
nilradical, and the kernel contains the span of its images.

`mem_splitCoinvariantExponents_of_polynomial` assumes a nonzero polynomial
map that factors through the quotient and intertwines the split action
with $\partial_H+(\nu+\rho)(H)$. Irreducibility gives finite generation,
so Osborne's theorem and admissibility give finite generation over the
nilradical enveloping algebra. Thus ordinary coinvariants are finite
dimensional. Only finitely many monomials occur in the images of their
basis vectors, hence in the whole image. Extract a monomial of maximal
total degree among those that occur. Its coefficient kills every directional
derivative, and defines a nonzero linear functional transforming by
$\nu+\rho$. This places $\nu$ in the normalized split spectrum.
