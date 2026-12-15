# Speh heads with the same center

A segment with center `c` is the twist by `ν^c` of a centered segment of a unitary cuspidal
class (`exists_unitary_of_hasCenter`, through `eq_tadicCenteredSegment` and
`hasCenter_tadicCenteredSegment`). After the twist by `ν^(-c)`, a Langlands head of its
centered multisegment is an irreducible unitarizable Speh representation
(`segmentFactor_isUnitarizable_of_hasCenter`, from `SpehUnitarizabilityProof` and the
compatibility of Langlands heads with real twists).

`prod_isIrreducible_of_hasCenter_eq` proves: if `S` and `S'` are Langlands heads of the
centered multisegments of segments with the same center, then `S × S'` is irreducible.
The proof twists both factors by the common `ν^(-c)` (`normalizedProduct_isIrreducible_of_twist`)
and applies Bernstein's theorem that a product of irreducible unitary representations of
general linear groups is irreducible (`bernsteinUnitaryProductIrreducibility`).

Source: J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
representations of GL(N) (non-archimedean case)*, Lecture Notes in Math. 1041 (1984);
M. Tadić, Ann. Sci. ÉNS 19 (1986).
