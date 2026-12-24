# Invariant rows indexed by unipotent classes

For the invariant descent of Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), fix a term $X$ at a rational semisimple
lift $s$. The rows of *A stable trace formula I. General expansions*,
§2, (2.4) and (2.6), on this fibre are assembled from the unipotent
classes of the neutral descendant.

`InvariantTerm.IndexedRows` specifies the data on exactly those local
conjugacy classes which contain rational unipotent points in the given
component. It includes an adelic level lift, hyperspecial descended levels
outside $S$, local unipotent representatives, orbital measures with
normalizations, the unipotent projection and conjugation compatibilities.
The ambient rows belong to the specified block, satisfy the raw (2.4)
comparison at the Jordan product with $s$ and realize one common ambient
raw function. These comparisons are hypotheses.

`IndexedRows.rows` assumes the unipotent outside statement and adelic
levels on the ambient component. The local representatives give finiteness
by `UnipotentIndices.finite`. The normalized points are distinct by
`Ratios.distinct`. The descended levels are adelic by
`GlobalDescendant.adelicLevels`, so `UnipotentIndices.meets` supplies
the level test for every chosen rational point. Multiplying by $s$ gives
`pairAt` at each index. The rational component comparison gives
`existsUnique_pairAt`, proving `IndexedRows.complete` even without using
the outside test on the pair being covered.

`InvariantSum.ofIndices` performs this construction on each fibre of
nonzero weight. The result supplies `InvariantSum.CompleteRows` for the
common raw function, as used in `CompleteRows.exists_expansion`.
