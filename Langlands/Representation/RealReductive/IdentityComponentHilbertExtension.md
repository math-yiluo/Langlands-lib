# Hilbert representations of a connected group's identity component

In a connected group every element lies in the identity component. Pulling
back the action along the inverse of the subgroup inclusion yields
`HilbertRepresentation.extendFromIdentityComponent`. Its restriction is the
original representation. Irreducibility and unitarity pass to the extension
because the underlying operators are the same.

The predicate `IsNondegenerateLimit` asks for a finite internal sum of
invariant subspaces. For an irreducible limit with nondegenerate data on a
connected group, use the whole Hilbert space as the single summand. The
top-submodule equivalence intertwines its action with the original action.
The invariance of limit data under equivalence then supplies the witnesses
required by `IsNondegenerateLimitSubspace`.
