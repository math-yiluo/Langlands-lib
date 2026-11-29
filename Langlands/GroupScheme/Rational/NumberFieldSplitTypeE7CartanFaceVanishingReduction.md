# Cocycle vanishing for simply connected split Cartan faces of type E₇

`NumberFieldSplitTypeE7CartanFaceVanishingReductionStatement` concerns a simply connected
group scheme over a totally complex number field with a supplied split pinning. An
injection of the pinning's simple vertices into `Fin 7` identifies every ordered Cartan
entry with the corresponding entry of `CartanMatrix.E 7`. The injection misses at least
one vertex. Given `NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement`,
every cocycle of the group on a finite Galois field cover is a coboundary on that cover.

`TitsIndexData.exists_cartanEquiv_of_splitPinning` compares the ordered Cartan entries
of an actual Tits index and a split pinning of the same group over a field. It compares
the two geometric pinnings over the separable closure by a based root-datum equivalence
and uses the canonical equivalence of the split pinning with its scalar extension.

## Proof

`numberFieldSplitTypeE7CartanFaceVanishingReduction` uses the finite product of
almost-simple factors given by simple connectedness. Each factor has a split maximal
torus. The induced base of its actual root datum maps into the ambient simple base,
preserving all Cartan entries. Over the algebraic closure the factor stays almost simple
by the split maximal torus ascent theorem. The comparison with the factor's Tits index
therefore gives an exact proper Cartan embedding to which the absolute classification
applies.

The entries inherited from `E 7` are simply laced, excluding the `B`, `C`, `F₄` and
`G₂` alternatives. The rank is less than seven, excluding `E₇` and `E₈`. Every vertex
of each split factor is distinguished and fixed by the star action. The type `A` case
uses the inner Hasse kernel from reduced-norm locality. The type `D` case uses the
vector-vertex Hasse kernel with the vertex numbered zero. In both cases, the cocycle is
locally trivial by simple connectedness and total complexity of the base field. The
`E₆` case uses the supplied inner quasi-split vanishing. The factor coboundaries combine
into a product coboundary, which the product isomorphism transports to the given group.

## Mathematical origin

The reduction isolates the split derived-group vanishing used at the end of
Proposition 6.22, printed p. 378 (PDF p. 388), in V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory* (1994). The formulation on a supplied proper
Cartan embedding follows from the decomposition of simply connected semisimple groups
and the classification of their simple Cartan matrices. The conditional form uses only
the `E₆` vanishing input once the type `A` and `D` Hasse kernels are applied.
