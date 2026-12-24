# The infinitesimal character of an irreducible summand

Let \(G\) be connected reductive over a number field, with the indicated
smooth structure at infinity. Suppose a representation of \(G(\mathbb A)\)
on a complex Hilbert space preserves norms and has continuous orbits on
\(G(F_\infty)\). For each irreducible closed invariant subspace \(V\),
`existsUnique_infinitesimalCharacter` proves that there is a unique complex
algebra character of the centre of the complexified enveloping algebra
acting by its values on every smooth vector lying in \(V\).
`irreducibleInfinitesimalCharacter` selects it without reference to a
finite level. The conclusion is the infinitesimal character condition
`HasInfinitesimalCharacter` of the discrete selection.

The proof restricts the bounded action to \(V\) and uses
`irreducible_invariantSubmodule` for topological irreducibility.
`exists_fixed_smoothVector` with the trivial subgroup gives a nonzero
smooth vector. Smoothness passes to \(V\) by
`isSmoothVector_invariantSubmodule`. On this smooth domain,
`smoothDomain_center_scalar` gives scalar action separately for each
central element. Evaluating the endomorphism algebra identities on the
nonzero vector proves that these scalars respect sums, products, the
unit and complex scalars. This is `exists_character_of_scalarAction`.

The inclusion of \(V\) intertwines the two archimedean actions.
`envelopingAction_twistedSmoothMap` applied with the identity automorphism
transports the equations to the ambient space. Uniqueness follows by
evaluating two proposed characters on the same nonzero smooth vector.
