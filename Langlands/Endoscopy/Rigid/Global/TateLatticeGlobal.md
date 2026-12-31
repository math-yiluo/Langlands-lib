# The global correction with idèle class coefficients

`principal_expression` applies `removeDegree` to the projection from idèles to idèle classes. The equivariant map of place coordinates to idèles satisfies the cocycle identity by evaluation. Each coordinate projects to the same class, given by the global component at a reference place, which exists by admissibility.

The global component represents `tateFamily` by the fundamental hypothesis. Its generation and restriction properties give the subgroup conditions from global class field theory. For each subgroup the first cohomology vanishes and the restricted class generates the second cohomology of order the subgroup size. Thus the class satisfies `IsTateClass`.

To use `sections`, `transport` gives the lattice an action of the actual Galois group through the inverse of the quotient identification. It transports the cochain equation and reindexes both finite sums in the conclusion. This provides the norm and primitive needed by `removeDegree` for the expression from `assemble`. As the original cocycle projects to zero, the result has both degree zero and a cochain projecting to zero.
