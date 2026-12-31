# The measure input to fixed-level equivariance

`StandardActionReductionStatement` states an implication between two internal
formulations of the geometry and action in the standard integral. The integral
convention is that of J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §1.9, p. 21. The twisted action uses the half-modulus as in
§2.5 (3), p. 37.

Assume `TwistedRadicalQuotientStatement`. For two charts with the same Levi
inclusion and twisted embedding it supplies, for every compatible measure,
the change of variables on the left quotient of the target radical by its
intersection with the source radical. The inverse twisted adjoint at a Levi
point followed by right translation has pushforward factor equal to the target
half-modulus divided by the source half-modulus at that point.

The conclusion is `StandardActionStatement` from `StandardOperatorLaws`.
For any two rational chambers, take a continued standard family between the
full fixed spaces at the common level and any two realizations of twisted
induction as specified there. At every parameter in the supplied regular set,
if both integrated actions of a test function factor through the respective
fixed-space inclusions, the standard operator intertwines their restrictions
to those spaces. This formulates the role of the quotient factor in converting
the source normalization to the target normalization. The implication leaves
the geometric measure identity as a hypothesis.
