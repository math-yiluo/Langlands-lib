# Adjointness from a square of cocharacters

`CocharacterComplex.Evaluation` records evaluation of integral forms on the two geometric groups. These evaluations must respect the actions and make pullback along the lattice differential adjoint to the point differential. The coefficient group and the action map from the group of the dual complex to the geometric Galois group are explicit parameters.

`Evaluation.cup` turns these evaluations into a `TorusLogCup` by reading both periods as integral forms. The pullback identity `LatticeExponential.period_map` applies to each inverse action and to the differential. It reduces the three cup axioms to those of `Evaluation`.

Given a square on points and a square on cocharacters, `Compatible` asks for the two ordinary identities for evaluation against pullback. `Compatible.adjoint` uses the induced map on logarithms and the pullback identity on periods to obtain `TorusLogCup.Adjoint`.

For free lattices the exponential is onto in each degree. `pairing` applies `TorusLogCup.onCycles` with a character of second cohomology. For the same character on the two sides, `Compatible.natural` deduces naturality of the resulting pairings from adjointness and preservation of the dual regularity predicate. Thus comparison on cochains follows from identities on integral forms and individual points.
