# Matching Weil labels to the given bases

This file proves `starAubertWeights : StarAubertWeightsStatement`, with
all universe parameters of the statement in their order. The four
auxiliary lemmas `restrict`, `character`, `label_iff` and `extend` are
private, in the namespace `StarReadsBases`.

**Trace of a realized block on the Weil group.** Let `X` be a
`WeilArthurBlock` whose Weil–Deligne representation `X.φ` is trivial on
the Deligne factor `SL₂`. The lemma `restrict` shows that the trace of
`X.A` at `((w,1),1)` is the character of the Weil representation
`X.weil` at `w` times the Arthur dimension `n`. Triviality on `SL₂`
removes the diagonal correction in `wdWeil`, so the character of
`X.weil` at `w` is the trace of `X.φ (w,1)`. The tensor identity
`X.tensor` writes each diagonal entry of `X.A` as a product of a
diagonal entry of `X.φ (w,1)` and one of the Arthur representation at
the identity. Summing over the diagonal, reindexed by `finProdFinEquiv`,
multiplies the trace of `X.φ (w,1)` by the trace of the Arthur
representation at the identity, which is `n`.

The lemma `character` applies this to every block of the residual row,
using the fields `identifies` and `trivialDeligne` of the realization
`R`. Division by the positive Arthur dimension gives
`starBaseTrace B p.residual j w` as the character of `(R.block j).weil`
at `T.field₀.move w`.

**Labels and normalized traces define the same partition.** The lemma
`label_iff` shows that `R.label j = R.label k` holds exactly when the
normalized traces `starBaseTrace B p.residual j` and
`starBaseTrace B p.residual k` agree. The embedding `R.basis` is
injective and `R.weil` identifies `R.basis (R.label j)` with
`(R.block j).base`, so equality of labels is equality of these bases.

- If the bases agree, `basisOf_eq_iff` gives equivalences from the Weil
  representations of both blocks to a common representative.
  Equivalent representations have equal characters
  (`traceFunction_eq_of_equiv`), so the normalized traces agree by
  `character`.
- If the normalized traces agree, the characters of `(R.block j).weil`
  and `(R.block k).weil` agree on the whole Weil group, since
  `T.field₀.move` is surjective. The exact constituent calculation
  `weilConstituents_of_trace`, applied to a singleton family, then
  equates the Weil constituents, and `weilConstituents_irreducible`
  reduces both sides to the bases of the two irreducible blocks.

**Extension of the matching.** The lemma `extend` is combinatorial. Let
`a : W ↪ Y` be an embedding, `I` a finite type, and `f : I → W`,
`g : I → Y` maps with `f j = f k ↔ g j = g k`. Then some embedding
`b : W ↪ Y` satisfies `b (f j) = g j` for all `j`. For each element of
the finite image of `f` choose a preimage. Both `a` and the map sending
such an element to the value of `g` at its preimage are injective on
this image. `Equiv.Perm.exists_extending_pair` gives a permutation `σ`
of `Y` carrying the first map to the second, and `b` is `a` followed by
`σ`.

**The theorem.** Fix a realized case `R`, bases `D` of the residual row
with `StarReadsBases D`, and an embedding `a : W ↪ I.Class`. Combining
`label_iff` with `StarReadsBases D` gives
`R.label j = R.label k ↔ D.base j = D.base k`. The lemma `extend` with
`f = R.label` and `g = D.base` yields an embedding `b` sending each
occurring label `R.label j` to `D.base j`. The duality and middle weight
conclusions are then the fields `D.fixed` and `D.middle` of the bases.
