# Characters contained in a Heisenberg representation

Let `[𝔄, n, 0, β]` give the groups `H¹ ⊆ J¹` (`simpleHGroup`, `simpleJGroup` at level one), let
`θ` be a simple character of `H¹` and let `η` be a representation of `J¹` over `θ`
(`IsHeisenbergRepresentation`, Bushnell–Kutzko (1993), (5.1.1)).

## Generic lemmas

- `exists_eigenvector_of_functional`: in a semisimple representation, a nonzero linear form that
  transforms by a character `χ` is nonzero on some `χ`-eigenvector. A complement of its kernel is
  a line on which the group acts by `χ`.
- `intertwines_characterRepresentation_one`: two characters agreeing on the intersection of
  their domains intertwine at the identity.
- `exists_eigenvector_of_equiv` transports a nonzero map from a character `α` of a subgroup
  into a representation equivalent to `η`. Its value at `1` gives a nonzero `α`-eigenvector
  of `η`.
- `exists_intertwiningMap_of_eigenvector`: an eigenvector gives a nonzero map from the character.

## Deep unit groups

For a lattice chain `L`, `unitFiltration_subgroupOf_simpleJGroup_normal` shows that every
`U^k(𝔄)` meets `J¹` in a normal subgroup, using the published normalizer theorem.
`unitFiltration_subgroupOf_simpleJGroup_finiteIndex` and
`unitFiltration_subgroupOf_simpleHGroup_finiteIndex` show that for `k ≥ 1` it has finite index in
`J¹` and in `H¹`.

## Containment

`isHeisenbergRepresentation_of_coind_summand` assumes `H¹` has finite index in `J¹` and
`θ` is defined and trivial on `U^k(𝔄)` for some `k ≥ 1`. The latter condition comes from
`simpleCharacter_trivial_on_deep_units` in the application to simple characters. Every
irreducible summand `S` of the coinduction of `θ` from `H¹` to `J¹` is a representation
over `θ`. Its smoothness and finite dimensionality are inherited from the coinduction.
Evaluation at the identity is a
nonzero linear form on `S` transforming by `θ` under `H¹`, and `S` is semisimple on `H¹`. The
first generic lemma therefore gives a `θ`-eigenvector in `S`.

`exists_heisenberg_eigenvector_of_agree` assumes that representations of `J¹` over `θ` are unique
up to equivalence, which is part (b) of Bushnell–Kutzko (5.1.1). Let `α` be a character of a
subgroup `K ≤ J¹` that agrees with `θ` on `K ∩ H¹`. Then `η` contains a nonzero `α`-eigenvector.
The two characters intertwine at the identity, so `α` maps nontrivially into the coinduction of
`θ`, which is semisimple. Some irreducible summand receives `α`, and that summand is equivalent
to `η`.

In Bushnell–Kutzko (5.1.14), printed p. 164, this is the step showing that the representation
induced from a Heisenberg representation contains a transferred simple character.
