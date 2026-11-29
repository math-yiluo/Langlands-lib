# Two extensions of an irreducible representation differ by a character

Module: `Langlands.BushnellKutzko.CharacterTwistOfExtensions`.

- `exists_character_twist`: let `κ` and `η` be representations of a group `Q` on the same
  finite-dimensional complex space, agreeing on a normal subgroup `N`, with `η` irreducible on
  `N`. Then there is a character `χ : Q →* ℂˣ`, trivial on `N`, with `κ(q) = χ(q) η(q)` for all
  `q`. For each `q` the operator `η(q)⁻¹ κ(q)` commutes with `η(n)`, `n ∈ N`, because
  `κ(q) κ(n) κ(q)⁻¹ = κ(q n q⁻¹) = η(q n q⁻¹)`; by Schur's lemma
  (`Langlands.CyclicRestriction.end_eq_smul_one`) it is a scalar `χ(q)`. The scalar is nonzero
  and multiplicative because the operators `η(q)` are invertible, and it is `1` on `N`.
- `isIrreducible_comp_of_surjective`: the pullback of an irreducible representation along a
  surjective homomorphism is irreducible, since both have the same invariant subspaces.

In the proof of Bushnell and Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), Proposition (5.2.5), printed pp. 169–170, this compares two extensions of a
Heisenberg representation which agree on `J¹`.
