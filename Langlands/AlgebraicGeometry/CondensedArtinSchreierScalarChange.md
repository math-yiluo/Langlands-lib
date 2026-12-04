# Scalar change of condensed Artin–Schreier sheaves

Let `π` be the degree-`q` Artin–Schreier cover of `𝔸¹_k`, where `q = #k` is
invertible in the global sections of the condensed coefficient ring `Λ`.
The character sheaf is the image of the weighted average of deck translations
on `π_*Λ`. The weight of translation by `a` is `q⁻¹ ψ(−a)`.

`condensedArtinSchreierProjector_idempotent` checks the averaging identity for
this endomorphism. The cover splits after pulling back along itself. Evaluation
on the sheets detects equality and shows that composing translations adds their
labels. Reindexing the average then gives multiplication by `ψ(a)` upon
composition with translation by `a`. Applying this relation to the second
average proves idempotence.

Given a coefficient homomorphism `a : Λ → Λ'`, the definition
`condensedArtinSchreierSheafExtendScalarsIso` assumes the coefficient change
comparison for `π_*` on the regular coefficient module is invertible. It
composes that comparison with scalar extension of the regular module. The
naturality of the projector under the coefficient map makes this composite
intertwine the two projector maps. The image of an idempotent is a split
summand, and a functor carries the splitting to a splitting of the mapped
idempotent. This gives the underived scalar change isomorphism without needing
exactness of scalar extension. The result
`condensedArtinSchreierSheafOfExtendScalarsIso` applies it to a global function by
commuting coefficient change with pullback along the morphism defined by the
function.

`isLocallyFree_condensedArtinSchreierSheafOf` applies the chart calculation for
the projectors to trivialize the sheaf along the pulled-back Artin–Schreier
cover. The comparison between the coefficient pullback and the module-object
pullback identifies these trivializations with the local-freeness condition.

These are coefficient and image calculations for the character summand in
Katz–Laumon 1985, Lemme (2.4.2), with the condensed projectors and sheet
calculations in `WeilConjectures.AlgebraicGeometry`.
