# Simple roots fixed by Frobenius

`SemisimpleTorusOrder.simple_fixed_count` compares the Frobenius permutation
of the absolute simple roots with `multiplicityOneSimpleRootCount`. It uses
a maximal split torus \(S\) factoring through a maximal torus \(T\) that
represents its centralizer, and a finite Galois splitting field \(K/k\) for
\(T\). The group over \(K\) is connected reductive. Semisimplicity is
unnecessary for this count.

The generic cocharacter of \(S\) gives a regular cocharacter of \(T_K\).
Use this cocharacter as its own regular refinement to form a face with the
chosen absolute base. `FaceSimpleRootRestriction.restrict_mem_simpleRelativeRoots`
puts the restrictions of these simple roots in the relative simple system.
The nonempty fibers of `SimpleRootFiber.fiberSet_nonempty` give surjectivity.

For a nonzero relative weight, scalar extension preserves its multiplicity.
The proof of `multiplicity_split` uses the decomposition of the extended
weight space as the sum over all roots restricting to that weight.
Independence of the absolute weight spaces and the split root line theorem
show that its dimension equals the cardinality of the fiber.

By `rootOrbit_eq_restrictionFiber_of_torusCentralizer` the whole restriction
fiber of each simple root is a single Galois orbit. The elementary counting
lemma `fixed_count` shows that restriction induces a bijection from simple
roots fixed by a generator to the relative simple roots with singleton fiber.
Arithmetic Frobenius supplies this generator over finite fields. The argument
also covers an empty simple system.
