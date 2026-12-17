# Descent of equivariant isomorphisms of scheme torsors

For any group scheme `G` over `S`, `FppfTorsor.classifying_isPrestack`
proves that `classifying G` is a prestack for `Scheme.fppfTopology.over S`.
This is the arrow descent part of `ClassifyingStackStatement` from
`Langlands.GroupScheme.TorsorPseudofunctor`. It holds without assuming that
`G` is affine.

## Testing descent on a sieve

The argument derives the prestack property from Mathlib's description of
`Pseudofunctor.IsPrestackFor` by full faithfulness of `toDescentData`.
Fix a scheme `X` over `S` and a covering sieve on `X` in the slice. Under
`Sieve.overEquiv` it gives an fppf covering sieve `R` on the underlying
scheme of `X`. Index the family by all `U → X` in `R`, with `U` regarded
as a scheme over `S` by composition. The lemma `ArrowDescent.sieve_eq`
shows that this family generates the original sieve in the slice.

Let `P` and `Q` be torsors on `X`. An arrow `d` between their canonical
descent data gives an equivariant isomorphism of their restrictions at
every index `U`. For a point `p` of `P` over `U`, lift it to a section of
the restricted torsor, apply the component of `d`, and project back to `Q`.
This defines `evaluate`. The identification of group elements over `U`
with points of the base-changed group respects the group comparison in
`reindex`, so `evaluate_smul` gives equivariance.

The general lemma `refinement` specializes compatibility of a morphism of
descent data to a refinement `V → U` and the identity of `V`. It relates
the component at `V` to the restriction of the component at `U` via the
pseudofunctor's composition isomorphisms. Composing with the pullback
projections gives `component_projection`. Applying this identity to points
yields `evaluate_refine` and naturality under refinement (`evaluate_nat`).

## Gluing and recovering the arrows

Pull `R` back to the total scheme of `P`. The evaluations on this sieve
form a compatible family in the presheaf represented by `Q` over `X`.
By subcanonicity they glue to a map `m` from `P` to `Q`. Separatedness on
every test scheme reduces equivariance of `m` to `evaluate_smul`.
`EquivariantMap.toHom` from `Langlands.GroupScheme.TorsorTwistDescent`
then makes `m` an arrow of the torsor groupoid.

For each `U`, take `V` to be the total scheme of the restriction of `P`
to `U`. Its identity map is the universal point of this pullback.
Evaluating there gives agreement of the restriction of `m` with the
component at `U` after projection to `Q` (`recover`). The base coordinate
is fixed, so `hom_ext_projection` gives equality of the arrows. Conversely,
`evaluate_map` computes evaluation of a restricted global arrow as
composition with its underlying map. Separatedness therefore gives
uniqueness. These two arguments prove `map_bijective`, which gives the
required full faithfulness for each covering sieve.
