# Irreducibility of unitarizable middle Verma cohomology

`Zuckerman.HasUnitaryMiddleFamily` asks for unitarizability of middle
cohomology in a fixed chamber, for every regular parameter $\lambda$ in
that chamber with $\lambda-\rho$ analytically integral and predicted
bottom weight dominant integral for the compact group. The module proves
that this suffices for `Zuckerman.IsFundamentalSeriesFamily` in degree
equal to the number of positive compact roots.

## Intersection without unitarity

`Zuckerman.middleVermaModule_intersecting` applies the detecting-shift
criterion to middle Verma cohomology. For the prescribed height bound,
choose $\mu=(n+1)2\rho$ with $n$ sufficiently large that the bottom
weight is forced for the shifted parameter. The shift is dominant and
analytically integral. Thus it preserves the regular chamber and the
integrality condition on the parameter minus $\rho$. Take a cyclic
finite-dimensional highest weight factor of weight $\mu$. The two
Verma tensor splittings give detection on cohomology. The shifted
cohomology is admissible and has the prescribed central character.
Its Blattner formula gives multiplicity one at the predicted bottom
and support above the bottom by sums of positive roots, as required
for the intersection criterion.

## From intersection to irreducibility

For a nonzero admissible unitarizable module with this intersection
property, `GKModule.isIrreducible_of_intersecting` considers the orthogonal
complement of any nonzero joint submodule $S$. Compact invariance and
infinitesimal skew-adjointness on the real form make the complement
stable under both actions, since the real form spans the complex Lie
algebra. Positivity makes the intersection with $S$ zero. The complement
must therefore vanish.

The functionals given by pairing with vectors of $S$ now separate points.
They form a compact-stable space of compact-finite functionals. By
admissibility and `KFiniteDual.mem_of_separating` they contain all such
functionals. In particular every vector gives the same functional as
some vector of $S$. Definiteness makes these vectors equal.

`Zuckerman.fundamentalSeriesFamily_of_unitaryMiddle` uses multiplicity
one at the bottom to ensure nontriviality. It combines the resulting
irreducibility with admissibility, the assumed positive forms and the
Blattner formula.
