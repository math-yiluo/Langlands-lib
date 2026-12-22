# Return of the unipotent comparison to the original places

Arthur, *A stable trace formula I. General expansions*, §10, pp. 138–141,
reorders the endoscopic terms of a change of places using induction on
proper auxiliary groups. This module carries out that induction on the
identity part, using the finite flag formula and its stability properties.
In particular the argument can start at a purely archimedean set $V$.
It requires the local identities at the enlargement and makes no appeal
to a change-of-places theorem with an extra lower bound on $V$.

## Inputs

`StableLevel.ReturnInputs` concerns a single identity part $p$ at $V\subseteq S$.
It requires the restriction laws, finiteness of the generated ordinary
indices in the part, elliptic support and product laws at $S$, and the
invariant unipotent formula `UnipotentFormulaAt` for each ordinary unipotent
index at $V$. In the quasi-split case it also requires `StabilityInputs`
for the tensor products and constant terms.

`CoefficientCase.ReturnRange` specifies which levels at a common $S$ are
used. Each has the above inputs. Closure supplies the proper auxiliary
families, their identity parts and levels in the same range, and the
`Reindexing` data for the two finite expansions. These data include the
fibre counts, weighted fundamental lemma and match of the individual factors.
`EnlargedComparison` asks for the unipotent coefficient comparison at $S$
for the full group and the proper Levis of each such level. `Covers` asks
that there be a level for every identity part of the case of interest.

## Proof

Assume `CoefficientRecursionStatement` and `InvariantGenerationStatement`.
The enlarged comparison gives stable sources by `stableSource_of_comparison`.
`vector_eq` proves

$$
  \text{elliptic vector} = \text{proper elliptic sum} + \text{contribution}
$$

by induction on an upper bound for `inductionRank`. For a proper auxiliary,
the rank decreases by the first assertion of the coefficient recursion. The
auxiliary is quasi-split, so the induction hypothesis identifies its old
residual with its `stableVector`. The invariant formula gives the old elliptic
vector as the block at $S$ by `ellipticVector_eq_block`. The formula
`block_eq_flags` now gives the displayed identity. In particular no residual
formula at $V$ is assumed for any group in the range.

`unipotentResidual` evaluates this equality on the relevant tests and applies
`contribution_apply`. Finally `unipotentComparison` uses the stable span
condition in the quasi-split case to read off the two coefficient conclusions
from the residual identity. The proof does not use separation of central
translates at $V$.
