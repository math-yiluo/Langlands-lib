# The smooth de Rham resolution at a normalized Harris level

For a Harris signature chart of rank \(r+1\), let \(W\) be a
finite-dimensional normed complex vector space with compatible real scalars
and a complex-linear representation of the rational similitude group.
`normalizedBallFormShortComplex` links closed \(W\)-valued \(i\)-forms, all
smooth \(W\)-valued \(i\)-forms, and closed \(W\)-valued \((i+1)\)-forms on
the negative ball. Its maps are inclusion and exterior derivative.
`SmoothFormResolution` proves short exactness on the convex ball.

`normalizedTransportFunctor` takes sections over the real sign and finite
right coset coordinates, with the rational action from
`HarrisNormalizedSmoothTransport`. A map of representations induces a
pointwise map of sections, so exactness lifts by taking an inverse image in
each fiber. `normalizedTransportFunctorHecke` makes the finite
double-coset operator natural under these pointwise maps.

For division data, `normalizedSmoothResolution` packages the resulting
short exact sequences as a group cohomology resolution. At a chart point,
`normalizedRealTransition_chart` identifies the real transition on the
rational stabilizer with the conjugated embedding in the real unitary
group, using the chosen representative of the real sign. This embedding
identifies the stabilizer with a discrete lattice with compact left
quotient. The smooth orbit cutoff of `HarrisUnitaryBallCutoff` makes the
smooth form representation acyclic in positive degrees. The group
cohomology isomorphism induced by the stabilizer isomorphism transfers
acyclicity to the fiber. Evaluation at the finitely many chart points,
via `OrbitEvaluation`, then gives acyclicity of the representation of
sections.
