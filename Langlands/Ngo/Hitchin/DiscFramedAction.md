# Direct disc model of the framed Picard action

This construction spells out the modification by a centralizer torsor in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15.1, pp. 84–86.
It applies over a test algebra on a smooth separated curve over a perfect
field, with a finite set of closed marks and chosen disc coordinates.
It uses the affine, flat, locally finitely presented groups of the gluing
construction, affineness of the characteristic morphism and a stabilizer
evaluation. A fixed pair $P$ supplies the reference on the open complement.
The frame action $F$ is an input here.

For a tuple $L$ of Picard modifications, a tuple $M$ of pair modifications
and a mark $x$, `DiscProduct.framedActionAt` constructs a
`HiggsFiber.FramedDisc` for the three modifications at $x$ from $L$, $M$
and `localAction` applied to $(L,M)$. The maps `torsorAt` and `pairAt` read
the individual components with the trivial torsor and $P$ restricted
directly to the open. `openFrames` expresses $F$ using these restrictions.

The construction takes one simultaneous realization from `actionComponents`.
Its global torsor and pair are independent of $x$. On the disc we compose
the first comparison with `torsorDisc` and use `markPairIso` for both pair
comparisons, via the equivalence with the quotient of the fixed field space.
The resulting isomorphisms preserve the identifications on the puncture.
The third open frame is the image of the two input frames under $F$ after
changing the restriction functors by their defining equalities. This gives
a direct local model without an assertion about representability of the
modification spaces.
