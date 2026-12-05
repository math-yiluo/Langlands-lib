# Rationality on the open decay region

`domain_twist_eq_top` combines the full scalar domain with the standard
intertwining domain theorem, using compatibility of the quotient measure
and the modulus identity. This produces the full-source intertwiner on the
decay region and hence its restriction to the fixed compact pictures.

`isRationalOperatorOn_decayRegion` applies the uniform numerator theorem
with the opposite Iwahori contraction bases and the admissible finite-length
Levi representation. Local domination gives weak continuity of the compact
operators. The scalar compact-picture tests separate the target, so the
transported local Laurent divisibility theorem removes the denominator's
zeros on the open decay region. The result is a rational operator family
on that region, providing the input to
[continuation on the scheme characters](UnnormalizedContinuation.md).
