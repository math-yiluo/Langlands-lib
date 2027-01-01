# Generating the complementary space at additional finite places

`OutsideSpanStatement` is an internal test space construction for the
variation of local factors in Arthur §7.4 and Mok §8.4. The measure data
are those of `OutsideCoordinates`. Thus the finite coordinates use local
Haar measures restricted to the specified open subgroups. Assume sigma
finiteness for the full local measures and the remaining measure.

Starting with an outside space `T` on the remaining group, take the complex
span of pure tensors of identity tests with roots of `T`. For the new tests
take the complex span of identity tests tensored with elements of `T.products`,
the span of mixed convolutions of remaining roots. The assertion is that
these two prescribed submodules are the roots and tests of an outside space.
In particular arbitrary pairs of roots in the first span give integrable
convolution integrands and functions in the second span.

Normalized indicators inside any allowed local levels give permitted tensors
of roots. The statement makes no claim on membership in an adelic Hecke
space or on values of the stable distributions.
