# Reflection compatibility at a regular value

This is a descent argument for the continuation and normalization of the
orthogonal intertwining operator of AGIKMS (arXiv:2410.13504v3, §1.7 and
Appendix A.6). It uses special-group regularity as a hypothesis. A
regular value may lie outside the common open dense domain of the
meromorphic scalar tests.

`compatible_at_limit` works with a family indexed by a complex normed
space. The flat chart conditions are imposed along the chosen parameter
maps and at the two reference parameters. Assume the special coefficients
are unitary, the target is admissible, the family has meromorphic tests,
and the two reflection laws are compatible on the intersection of the
test domain with a nonempty open set. At the specified point assume the
special operator is continuous in the smooth topologies and its scalar
tests give the limits from the test domain.

First use finite-dimensional pairing on a compact-finite input to deduce
the same limit assertion for any fixed algebraic functional on the
output. It uses closure of scalar limits under finite sums and products.
For the two sides of the reflection equation one can therefore test
against a Hilbert functional and its composition with the target
reflection. Meromorphic continuation gives equality on the common
domain. Density of that domain makes the filter at the point nontrivial,
so the two limits coincide. Separation by the Hilbert dual and
injectivity of the smooth embedding give the equation on compact-finite
inputs. Smooth continuity of flat transport, reflection and the assigned
operator extends it by density. Returning from the fixed picture proves
compatibility in the requested fiber.

`compatible_at_imaginary` applies this to a scalar multiple of a compatible
family on the open overlap. This allows the reciprocal normalizing factor
there, with no assumption on its value at the specialization. A purely
imaginary inducing exponent added to a purely imaginary twist remains
imaginary, so the special regularity hypothesis applies at their sum.

`regularLift` takes a `WeylLift.MeromorphicFamily` with `RegularAt` and
reflection data over the entire source dual. It constructs the full
intertwiner, proves its two restrictions and proves smooth continuity.
For a proper invariant parameter subspace the parameterized theorem
`compatible_at_limit` applies directly to special tests on that subspace.
