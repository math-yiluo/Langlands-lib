# Evaluation on the common regular region

`compactOperators_eq_scalar_mul_regularGerm` identifies the untwisted
operator tensor in Waldspurger VI.4.1(ii), printed p. 313, using the
regular germ of the normalized comparison. Its scalar is extracted
from the round trip of the two dual operators at the inverse parameter.

The proof intersects the regular regions of the three full-domain
continuations with the ambient neighborhood of the normalized germ.
Both operator tensors are rational there. On a nonempty open subset
of the genuine generic locus, the full-domain operators agree with the
continued pairs defining the normalized tensor. The inverse formula
in `ScalarInverseData` identifies the two rational operator values on
this subset. Rational uniqueness extends equality to the entire common
regular region, where the normalized germ evaluates to the compact
value of the unitary comparison.

`tendsto_oppositeCoefficient_of_regularGerm` combines that equality with
continuity along the modulus shift and evaluates the resulting compact
comparison at the identity in both factors.
