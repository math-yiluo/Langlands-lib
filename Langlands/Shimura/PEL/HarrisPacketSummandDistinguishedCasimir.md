# The trace Casimir on the distinguished factor of a Harris summand

The inclusion `harrisPacketDistinguishedLie` takes a traceless matrix to the
distinguished archimedean place with all other Lie coordinates zero, then
pulls it back through the Harris chart. The trace-normalized Casimir of this
factor maps to the centre of the actual enveloping algebra. Indeed, the
adjoint action on the ideal factors through the traceless projection at the
distinguished place. Applying multiplication in the enveloping algebra to
the invariant Casimir tensor gives commutation with every generator.

`harrisPacketSummandDistinguishedCasimir` proves that this Casimir acts on a
Lie-stable summand and on the algebraic coefficient by the same scalar when
the original representation has the dual infinitesimal character. The
enveloping action on each representation is the trace-normalized Casimir
operator of its restricted Lie action. For the dual action, the two signs
cancel and transposition reverses the order of the factors. Swapping the
matrix indices restores the original Casimir, so evaluation against all
linear functionals recovers the scalar on the coefficient.
