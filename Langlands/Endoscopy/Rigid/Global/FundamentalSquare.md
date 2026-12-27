# Fundamental group maps at a completion

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, pp. 57–58, localization uses a
maximal torus of the source and the corresponding torus in the quotient.
`CompatibleChoices f` records two presentations and a factorization of
the restriction of \(f\) to the first torus through the second. Such
choices exist for every map of connected reductive groups by
`Choice.exists_torusFactorization`.

`fundamentalCompletion` starts in the fixed global presentation, changes
to the specified presentation, uses `completionAtChoice`, and compares
the resulting presentation with the fixed local one. The equivalence
intertwines the Galois actions via the decomposition homomorphism.

`mapTo_factor` computes the induced map on a cocharacter in compatible
presentations using the geometric restriction law for algebraic
fundamental groups. The factorization persists after base change.
Applying this calculation over both fields and invoking naturality of
`completionLattice` proves `completionAtChoice_map`. Naturality of
the canonical changes of presentation then gives
`fundamentalCompletion_map` for the fixed global and local groups.
The comparison retains the compatible choices as parameters.
