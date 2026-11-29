# Character congruences under isomorphisms of fields

Character congruence `characterCongruence ω G r` is the subgroup of points `g`
such that `ω(χ(g)) = 0` and `ω(χ(g) - 1) ≥ r` for every rational character `χ`. The extended
character congruence `extendedCharacterCongruence k L ω G r` applies this
condition after scalar extension to `L`. This file proves that these subgroups
are carried along compatible isomorphisms of fields that preserve the
valuations.

`characterCongruence_le_comap_of_bijective` treats an extension `L → M` of
degree one whose valuations agree on `L`. Each character `χ` over `M` has a
norm character `normCharacter χ` over `L`, and `normCharacter_eval` evaluates
it through the norm `M → L`. A degree-one extension has the inverse of the
structure map as its norm (`Algebra.norm_algebraMap` with finrank one). So the
condition for `normCharacter χ` over `L` is the condition for `χ` over `M`.
`map_mem_characterCongruence` is the pointwise functoriality of character
congruence along homomorphisms of groups.

For a tower `k → L → M`:

- `rationalExtend_rationalExtend_mem_characterCongruence_of_bijective` moves a
  point of the extended character congruence over `L` up a degree-one step
  `L → M`.
- `rationalExtend_mem_characterCongruence_of_tower` and
  `rationalExtend_rationalExtend_mem_characterCongruence_of_tower` pass between
  the iterated base change through `L` and the direct base change to `M`. They
  apply `map_mem_characterCongruence` to the two directions of
  `towerBaseChangeIso`.

`baseChangeSectionHom_mem_extendedCharacterCongruence_fieldIso_square` is the
transport theorem. Let `e : k ≃+* K` and `f : L ≃+* M` form a commutative square
with the structure maps `k → L` and `K → M`, and let the valuations satisfy
`ωM (f z) = ωL z`. Then changing sections along `Spec e` sends the extended
character congruence of `G` over `L` into that of the base change of `G` over
`M`. The proof makes `K` and `M` algebras over `k` through `e` and `f`. The
point then climbs the degree-one step `L → M` and comes down the tower
`k → K → M`. Changing sections along `Spec e` is scalar extension
(`rationalExtend_hom_eq_baseChangeSectionHom`).

The geometric character congruences of induced tori in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §B.10 are such extended character
congruences over the separable closure. A Galois automorphism of the maximal
unramified extension extends to the separable closure and preserves its
valuation. This is the case that the proof of Remark B.10.15 in the
corrections of 1 November 2024 uses.
