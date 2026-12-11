# Degree bounds for twisted trace relations

For a linear map \(\sigma\) of a Lie algebra \(L\) over a field \(k\),
`degreeTwistedTraceRelations` is the span of
\(\iota(x)u-u\iota(\sigma x)\) with \(u\) in filtration degree at most \(n\).
These submodules increase with \(n\), lie in the full twisted trace relations,
and lie in filtration degree at most \(n+1\).

Suppose \(L=M+(1-\sigma)L\) for a Lie subalgebra \(M\).
`exists_degreeTwistedTraceRepresentative` represents a degree-\(d\) element
using an element of the same degree in \(U(M)\). The difference belongs to
the twisted trace relations with the second factor of degree at most \(d-1\).
In degree zero the representative is the same scalar.

The proof refines the word reduction in `EnvelopingTwistedTraceReduction`.
Changing one letter by \(x-\sigma x\) gives a relation whose second factor
is the product of the prefix and suffix. Commuting the letter past the
prefix and moving \(\iota(\sigma x)\) past that product produce
commutators of degree at most the combined length of the prefix and suffix.
Replacing all letters in turn, then inducting on degree to handle these
commutators, keeps every relation within the stated bound.
