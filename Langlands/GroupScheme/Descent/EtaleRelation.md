# The étale equivalence relation of an actual Čech datum

This module packages the all-test relation of a descent datum
`D : Langlands.GroupScheme.Descent.Datum p G` (for `p : S ⟶ B` and a group scheme `G`
over `S`) as an `EtaleEquivalenceRelation` when `p` is étale, and records how relatedness
behaves under reindexing. It is internal derived content: every statement unpacks the
published relation scheme of `Descent.DatumRelation` and its laws, and no source theorem
or effectivity assumption enters.

## Relatedness

`Datum.Related D a b`, for test-scheme points `a b : Z ⟶ G.X.left`, means that `a` and `b`
are the `source` and the `target` of a point `Z ⟶ D.relationScheme`.

## The étale relation

`etale_source` and `etale_target` show that both projections of the relation scheme are
étale when `p` is: the source is the base change of `fst p : Overlap p ⟶ S`, which is
étale as a base change of `p`, and the target is that projection for `snd p` precomposed
with the isomorphism underlying the overlap isomorphism of the datum.

`etaleRelation D`, for étale `p`, is the `EtaleEquivalenceRelation` with chart the total
space `G.X.left`, relation scheme `D.relationScheme`, and projections `t = D.source` and
`s = D.target`. Its monomorphism, reflexivity, symmetry and transitivity fields are the
published `relation_mono`, `relation_refl`, `relation_symm` and `relation_trans`.
The simp lemmas `etaleRelation_U`, `etaleRelation_R`, `etaleRelation_t`,
`etaleRelation_s` hold by definition, and `etaleRelation_related_iff` identifies
`D.etaleRelation.Related` with `D.Related`, also by definition.

## Cartesian square and reindexing

`relation_isPullback` states that the square with sides `D.source`,
`D.target ≫ G.X.hom`, `G.X.hom ≫ p` and `p` is a pullback. It pastes the published
pullback square `source_pullback` (source and `relationMap` over `G.X.hom` and `fst p`)
with the defining pullback square of `Overlap p`, and rewrites the bottom map with
`target_base`.

`related_arrow` shows that a point `a` is related to its transport `D.move a b h` to a new
base coordinate `b`, through the published relation arrow `D.arrow a b h`. Conversely,
`Related.eq_move` shows that in every related pair `(a, b)` the point `b` is the transport
of `a` to the base coordinate `b ≫ G.X.hom`; this is the published `move_relation`.

`Related.reindex_fst` shows that projection to the original group scheme preserves
relatedness: if two points of the base change of `G` along `q : V ⟶ S` are related for the
reindexed datum `D.reindex t q b w`, their images under `pullback.fst G.X.hom q` are related
for `D`. The proof writes the second point as a transport (`Related.eq_move`), computes
the projection of a reindexed transport with the published `move_reindex_fst`, and
concludes with `related_arrow`.
