# Irreducibility of a closed invariant subspace, restated for subsets

Module: `Langlands.Analysis.IrreducibleSubmoduleSubsets`.

## Statement

`Langlands.Analysis.subset_zero_or_superset_of_irreducible π P hPirr T hTP hTc hT0 hTadd hTsmul
hTinv`: let `E` be a module over a semiring `R` with a topology, `π a : E → E` a family of maps
indexed by `a ∈ G`, and `P` a submodule of `E` which is irreducible among closed `π`-invariant
submodules: every closed submodule `Q ≤ P` with `π a x ∈ Q` for all `a` and `x ∈ Q` is `0` or
`P`. Let `T ⊆ P` be a closed subset containing `0`, closed under addition and multiplication by
scalars, and `π`-invariant. Then any two elements of `T` are equal (so `T = {0}`), or every
element of `P` lies in `T`.

The semiring structure, the module structure and the topology are implicit arguments, determined
by `P` and by `hPirr`, not found by instance search. The statement thereby applies to a submodule
produced by a statement whose module structure on `E` was elaborated through a different instance
path, and transfers the irreducibility to subsets, which carry no module structure. The first
alternative is stated without the zero vector, so that it does not depend on the additive
structure either.

## Proof

`T` is the carrier of a submodule `Q ≤ P`, closed and invariant. By irreducibility `Q = 0`, so
all elements of `T` are `0`, or `Q = P`.
