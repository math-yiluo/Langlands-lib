# Algebraic conjugation and the point series

For the standard operators of AGIKMS, Theorem 6.5.1, Steps 1 and 2,
let $j=lp$ and $j'=l'p'$ denote the two Levi embeddings (written in
composition order in Lean). Suppose that the Levi isomorphism $i$
and the representative $g$ satisfy $j'(i(m))=g j(m) g^{-1}$ as
algebraic maps. `Mixed.Valuations.pointLift` obtains a lift on the
literal parabolics of rational points. The proof uses the point map
of the inner automorphism and uses $i^{-1}$ for the reverse inclusion
of Levi subgroups. `pointLift_commonLevi` recovers the source Levi
embedding inside the conjugated target parabolic.

`pointLift_levi` identifies the conjugation map in the coordinates
of the two Levi schemes. If each target character pulls back to the
corresponding source character, `pointLift_orders` then identifies
the integer valuation vectors by naturality of rational character
valuation. Thus `pointChange` applies `Valuations.change` to the two
actual point series using only the untwisted representation
equivalence in addition to the group and character data.

`pointChange_rep` and `pointChange_apply` give the representative
and the inducing map at every parameter. `pointChange_parabolic`
and `pointChange_radical` identify the pulled-back subgroups with the
images on rational points of $p'$ and $p'\circ n'$ followed by
conjugation by $g^{-1}$. This uses the point range of a composite
with an inner automorphism. These are the two subgroup equalities
used by `DiagonalBlocks.integral` when the second root presentation
is on that conjugate. Existence of the algebraic identification,
matching characters, series data and untwisted map for specific
blocks is a separate input.
