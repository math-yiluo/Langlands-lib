# Coordinates of a single-place idèle

Fix place embeddings into algebraic closures of the completions of
$F$, and an intermediate number field $E$ in its algebraic closure.
The finite and infinite projection formulas in `AdelicTorusProjection`
can be read in the coordinates of the places of $E$ selected by those
embeddings.

At a finite place the coordinate map followed by
`completionEmbeddingOfAlgHom` agrees with the prescribed maps on
$E$ and on the base adèles. At infinity use `realCompletionToClosure`.
Agreement on the base completion follows by passing to $\mathbb C$
and checking the two continuous maps on the dense copy of $F$.
Neither comparison requires a reality assumption.

The formulas for a single-place idèle follow from these identities
and the coordinate formulas of `IdeleCohomology`, `IdeleSemilocal`
and `IdeleArchimedean`. A translate has trivial projection if the
pullback of the target place differs from the source. Pullback
preserves the underlying place of $F$.

For a Galois extension, `finite_restrict` compares the two ways of
restricting the decomposition map by checking the image of each
element of $E$ in the local closure, as in the proof of
`brauerLocalization_unitsInflation`. Over a real place the stabilizer
consists of the identity and possibly complex conjugation. These
both come from the local group by `mem_real_range`, and conjugation
has nontrivial image when the upper place is complex.
