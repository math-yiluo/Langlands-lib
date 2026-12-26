# The global cocharacter group as a direct limit

Kaletha, *Global rigid inner forms*, §3.7, pp. 44–46, defines the global
rigid cocharacter group by passing to a direct limit of torsion groups.
`Tower.Admissible.limitEquiv` identifies that construction in the place
orbit model with the torsion subgroup of the absolute plus group. The
assumptions are an admissible tower for the chosen embeddings and a
coefficient action splitting at each stage. If it splits at one finite
index, `exists_splitting_tail` gives such a tail of any exhaustive tower,
and `Admissible.fromStage` preserves admissibility. At admissible levels
`Index.relations_eq` gives the augmentation relations in the finite
quotients.

## Descent by finite support

Given an absolute representative $f$, choose a level containing the
base places below its finite support. Project the positions to this
level as in `PlaceProjection`. The total coefficient remains zero. In
the sum of single-position divisors, each nonzero coefficient at a
distinguished absolute position is now sent to a distinguished finite
position. Every coefficient at another position belongs to the inner
submodule. Thus `Projection.map_numerator` gives a finite representative.

In `Projection.lift_project` the direct image of that representative
recovers the class of $f$. The round trip fixes distinguished positions
in the support. Write any other position there as a translate of its
distinguished point. Equivariance of projection and compatibility of the
lift show that the round trip moves it by an element acting trivially on
coefficients. For the inner coefficient at that position the resulting
single-position divisors agree modulo the relations. Summing proves the
claim. Since the map from this level is injective, any nonzero integer
annihilating the original class annihilates the finite class as well.

## Comparison map

`plusLimit` uses `Module.DirectLimit` over the natural numbers with
`torsionTransition`. Compatibility of the finite maps to the absolute
group supplies `limitToAbsolute`. Two limit elements can be represented
at one common level, where equality of their images implies equality by
`Index.toAbsolute_injective`. Surjectivity is the torsion descent just
proved. `Admissible.limitEquiv_of` computes the resulting linear
isomorphism on every finite representative as the restriction of
`Index.toAbsolute` to torsion.
