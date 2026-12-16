# The GL₂ Borel multiplier in completion norms

For a pair of local characters and an upper triangular matrix with
diagonal entries $a,d$, `borelMultiplier_norm` evaluates the multiplier as
$$
\sqrt{\|a\|/\|d\|}\,\chi_0(a)\chi_1(d).
$$
The norms are the native norms of the number field completion. This
formula uses the actual diagonal entries and allows ramified characters.

In the canonical local field data the normalized absolute value is the
residue cardinality raised to minus the uniformizer order. Expanding the
two terms of the modulus exponent and using multiplicativity of the
nonnegative square root on integer powers identifies the half modulus
with the square root of the ratio. The comparison of the normalized
absolute value with the completion norm gives the displayed formula.

`uniformizerLog` denotes the logarithm of the norm of the canonical
uniformizer. Its order is one and the residue field has more than one
element, so this number is strictly negative. This supplies the nonzero
local frequency in imaginary twists of the relative parameter.
