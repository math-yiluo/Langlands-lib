# Agreement on the indivisible root blocks

In the integer-shift range of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §13.5, write `r = r₀ + n` with `0 ≤ r₀ < 1`, `n` a positive
integer and `s ≤ r₀ + 2n`. This module shows that a product comparison agrees
with the integer-shift comparison `D.hom` of a congruence datum `D` on every
indivisible root block.

- `MoyPrasadHom.ofTruncatedCongruenceLieHom_eq_mk` computes the truncated
  congruence–Lie comparison on a point from a representative of its
  congruence–Lie value.
- `exists_rootBlockModel_congruence` gives, for a smooth closed representative
  `j : U → H` of a root subgroup and a starting depth `t`, a smooth model of
  `U` whose integral points map onto the root-block subgroup at depth `t`. Its
  level-`n` congruence subgroup maps onto the block at depth `t + n`. This is
  the model of Proposition C.5.1.
- `MoyPrasadCongruenceData.hom_eq_mk_of_modelHom` computes `D.hom` on a point
  coming from a smooth model that maps to the source model of `D`. The
  congruence–Lie map commutes with this morphism (Proposition A.5.19(3)).
- `rootBlock_congruence_lattice_bound` gives the inclusion of the level-`2n`
  Lie lattice of the source root model in the level-`n` Lie lattice of the
  denominator root model. Extend the inclusion of integral points to a
  morphism of models and take differentials.
- `MoyPrasadCongruenceData.rootData` assembles a root congruence datum from the
  two root models at starting depths `r₀` and `s − n`, with the level `n` of
  `D`.
- `MoyPrasadRootCongruenceData.hom_eq_mk_of_congruenceLieHom` computes the root congruence
  comparison of any root congruence datum from a representative of the
  congruence–Lie value. `MoyPrasadRootCongruenceData.hom_eq_mk_of_eq` does the
  same with the source model and the level given only up to equality.
- `MoyPrasadCongruenceData.rootData_commutes` records what the specification of
  a root comparison gives for the assembled datum: the image of the source Lie
  lattice is the root-block Lie lattice, and the root comparison commutes with
  the root congruence comparison.
- `MoyPrasadCongruenceData.eq_of_rootData` and
  `IsMoyPrasadProductHom.eq_congruence_on_rootBlock` conclude. Take a point of
  the root block at depth `r`, a preimage in the level-`n` congruence subgroup
  of the source root model and a representative `Z` of its congruence–Lie
  value. The root comparison, and hence the product comparison, sends the
  point to the class of the differential of `Z`. `D.hom` sends it to the same
  class through the morphism from the root model to the source model of `D`.
