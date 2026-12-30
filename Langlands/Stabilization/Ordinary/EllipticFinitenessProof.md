# Finiteness of the ordinary elliptic index set

`Langlands.Stabilization.Ordinary.ellipticFiniteness` proves
`EllipticFinitenessStatement`. For a global setting `S` over a number field
and an admissible finite set of places `V` satisfying `DenseInertiaOutside S V`,
the set `S.EellOutside V` of equivalence classes of relevant elliptic data
unramified outside `V` is finite.

The proof applies `ellipticFinitenessReduction` with three theorems.
In the connected complex algebraic dual group,
`matrixSemisimpleMaximalTorus` places the semisimple element of a datum
in a maximal torus. By `matrixMaximalTorusConjugacy` one can conjugate
that torus to a fixed maximal torus. This puts the data in a common
setting for comparison.

The arithmetic input `unramifiedOpenSubgroupsFinite` gives only finitely
many open normal subgroups of the absolute Galois group of bounded index
containing the images of inertia at all finite places outside `V`.
The restriction maps may come from any compatible embeddings of the
algebraic closures into the local algebraic closures.
The reduction uses this bound in `finite_invariants` and shows that equality
of the chosen invariants implies equivalence of the original data. Thus
the classes inject into a finite set.
