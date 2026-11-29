# The equivariant diagonal Poincaré bundle of a polarization-preserving datum

Let `p : U ⟶ B`, `A` an abelian scheme over `U`, `D : Descent.Datum p A.toGrp` a Čech
datum, `W : DualWitness A` and `lam : A ⟶ W.dual P` a dual-valued map. This module shows
that when the overlap isomorphism of `D` preserves `lam`
(`PolarizedEtaleDescentCompatible P D W lam`, from
`PolarizedAbelianSchemeEtaleDescentStatement`), the diagonal Poincaré bundle `(1, λ)^*𝒫`
on the total space of `A` carries an actual equivariant structure for the étale relation
`D.etaleRelation` (when `p` is étale): an isomorphism between its two pullbacks to the
relation scheme satisfying the cocycle condition. This is the descent datum of the line
bundle `(1, λ)^*𝒫` that accompanies the descent datum of the abelian scheme. The module is
internal derived content. The cocycle condition is proved by rigidity: both sides are
rigidified along the unit section, and global functions on an abelian scheme are the
functions of its base (the theorem `smoothProperConnectedGlobalFunctions`).

## The rigidified bundle

`bundle P W lam` is `poincareDiagonalBundle A W.hasDual (W.parameterMap P lam)`.
`rigidifiedBundle P W lam` is the same line bundle with a rigidification along the unit
section: the rigidified relative pullback of the Poincaré family `poincareFamily` along
the parameter map, then the rigidified pullback along `relativeDiagonal A`, which is
compatible with the unit sections by `unitSection_comp_relativeDiagonal`.
`rigidifiedBundle_forget` says that forgetting the rigidification gives `bundle P W lam`,
by definition.

## The unit section of the relation scheme

`relationUnit D` is the unit section of `(fst p)^*A`, whose total space is
`D.relationScheme`. Its compositions with `D.source` and `D.target` are the unit section
of `A` after `fst p` and `snd p` (`relationUnit_source`, `relationUnit_target`); the
second uses that the overlap isomorphism `overlapIso D` is a homomorphism. It is a
section of `D.relationMap` (`relationUnit_relationMap`). `relationMap_comp_relationUnit`
shows that a point of the relation scheme whose source is a unit point is the unit
point over its overlap coordinate.

## The identification on the relation scheme

`nonempty_relation_iso` shows that compatibility gives an isomorphism
`D.source^* (bundle P W lam) ≅ D.target^* (bundle P W lam)`. Compatibility identifies the
pulled-back parameter maps through the dual of the overlap isomorphism. The isomorphism
is then composed from the published comparisons `poincareDiagonalBaseChangeIso` (the
diagonal Poincaré bundle commutes with base change along `fst p` and `snd p`) and
`poincareDiagonalHomPullbackIso` (pullback along the overlap homomorphism), together with
`LineBundle.pullbackComp`.

`nonempty_rigidified_relation_iso` upgrades it to an isomorphism of the rigidified
pullbacks along `(D.source, fst p)` and `(D.target, snd p)`, by the published
`RigidifiedLineBundle.nonempty_iso_of_forget_iso` (the unit section of `(fst p)^*A` has
the structure map as retraction). `relationIso D hcompat` is the module isomorphism
underlying a chosen such rigidified isomorphism, and `relationIso_isRigidified` records
that it is rigidified in the sense of `Picard.RelationIso.IsRigidified` along
`relationUnit D`.

## The universal composable pair

`universalPair` is the total space of `(p1 p)^*A` over the triple overlap `Triple p`:
a point of `A` over the first coordinate of a triple. `universalFst D` and
`universalSnd D` are the relation points from that point to its transport to the second
coordinate, and from there to the third; `universalSnd_source` says that they are
composable. `universalUnit` is the unit section over `Triple p`. The structure map
`pullback.snd A.X.hom (p1 p)` is smooth, proper and geometrically connected, being a base
change of `A`; hence it is an isomorphism on global functions
(`universalPair_appTop_isIso`, from `smoothProperConnectedGlobalFunctions`).
`universalPair_universal` shows that every composable pair of relation points factors
through `(universalFst D, universalSnd D)`: the factoring map is built from the source
of the first point and the triple of overlap coordinates.

## The cocycle condition and the equivariant bundle

The lemmas `universalUnit_fst_relationUnit`, `universalUnit_snd_source`,
`universalUnit_snd_relationUnit`, `universalUnit_comp_relationUnit`,
`universalUnit_comp_fst` and `universalUnit_comp_snd` show that the three relation points
on the universal pair (the two given ones and a point `q₃` over the composite pair),
restricted along `universalUnit`, are unit points of the relation scheme with base
coordinates `p1 p`, `p2 p` and `p3 p`. With these, `relationIso_universal` applies the
rigidity argument `Picard.RelationIso.IsRigidified.cocycle` to `relationIso D hcompat` on
the universal pair, with `pr` the structure map to `Triple p` and `σ = universalUnit`.

`relationIso_cocycle` proves the cocycle condition `RelationIso.RelationCocycle` for
`relationIso D hcompat` with respect to `D.source` and `D.target`: transitivity of the
datum relation supplies the point `q₃`, points of the relation scheme are determined by
their endpoints (the published `relation_hom_ext`), and
`RelationIso.relationCocycle_forget_of_universal` reduces the condition to
`relationIso_universal`.

`equivariantBundle D hcompat`, for étale `p`, is the equivariant line bundle on
`D.etaleRelation` given by `EquivariantLineBundle.ofRelationIso` with presentation
`(D.relationScheme, D.source, D.target)`; relatedness for `D.etaleRelation` is by
definition the existence of a relation point. `equivariantBundle_bundle` says that its
underlying line bundle is `bundle P W lam`.
