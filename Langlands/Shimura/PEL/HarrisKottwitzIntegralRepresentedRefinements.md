# Represented tame refinements of integral Harris moduli

Given a tame arrow `f : U ⟶ W`, a sufficiently small level `W`, and a
representative of the integral Harris functor at `W`,
`IntegralRepresentation.exists_finiteEtale_refinement` applies
`integralLevelMapRelativelyFiniteEtale` to the coarse representing
isomorphism. The pullback gives a representative at `U` and its finite
étale projection is the level map induced by `f`.

`IntegralRepresentation.schemeIso` uses the full faithfulness of the
lifted Yoneda functor to compare two representatives by an isomorphism
over the prime-local base. `IntegralRepresentation.structureMap_properties_of`
transfers separatedness, local finite type and quasi-compactness by
composition with that isomorphism.

The integral moduli problem is described in Kottwitz, *Points on some Shimura
varieties over finite fields* (1992), §5, pp. 389–391. The opening paragraph
of §6, p. 392 describes the étale maps for changes of level.
