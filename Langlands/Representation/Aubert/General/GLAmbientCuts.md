# Simple roots in matrix order

For the diagonal torus in $\mathrm{GL}_n$ over a field, use the upper
cocharacter and its identification `edgeSimpleRootEquiv` of adjacent
matrix positions with simple roots. `ambientOrder` pulls the order of the
positions back to the roots. `ambientEdges` is the resulting order
isomorphism.

Given a finite set $s$ of cuts, `ambient_complement` identifies the simple
roots remaining after removing the image of $s$ with the root subset
of `ActualCutComplex.shape s`. Testing at the root of an arbitrary edge
reduces the assertion to the inverse law for the cut equivalence.
For a topological field (only the topological ring axioms are used),
`ambient_mem` then applies the rational subgroup formulas of
`GeneralLinearRationalIndexing` to this subset. Under the canonical
continuous matrix identification, membership in the rational parabolic
and its unipotent radical becomes membership in the corresponding
matrix subgroups of the cut shape.
