# Ordinary cohomology on a discrete space

Let \(T\) be a topological space with the discrete topology and \(R\) a
commutative ring.

`globalSections_preservesEpimorphisms_of_discrete` proves that the
global sections functor on sheaves of \(R\)-modules on \(T\) preserves
epimorphisms. Let \(F \to G\) be an epimorphism of sheaves and \(s\) a
global section of \(G\). An epimorphism of sheaves is locally surjective,
so near every point \(x\) the section \(s\) has a local lift. Restrict it to
the open singleton \(\{x\}\). Distinct singletons meet in the empty open
set, so these restrictions form a compatible family on the cover of \(T\)
by singletons. Their gluing is a global section of \(F\) that maps to \(s\),
by uniqueness of gluing in \(G\).

`isZero_ordinaryCohomology_succ_of_discrete` proves that
\(H^{n+1}(T, F) = 0\) for every sheaf \(F\) of \(R\)-modules and every
\(n\), where `ordinaryCohomology T R` is the right derived functor of
global sections. Global sections preserve finite limits and, by the first
result, epimorphisms, so they are exact and preserve homology. Hence they
carry an injective resolution, exact in positive degrees, to a complex
exact in positive degrees.

This is the elementary fact that a discrete space has no higher sheaf
cohomology, used for the base case of relative dimension zero in the
induction on relative dimension.
