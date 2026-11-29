# Normal `p`-subgroups of finite reductive groups

Module `Langlands.GroupScheme.Rational.FiniteFieldNormalPSubgroup`.

- `IsConnectedReductive.normal_pGroup_eq_bot`: let `k` be a finite field of characteristic `p`
  and `G` a connected reductive group over `k`. Every normal `p`-subgroup `H` of `G(k)` is
  trivial; that is, `O_p(G(k)) = 1`.

This is the familiar fact that a finite group of Lie type has no nontrivial normal `p`-subgroup
in its defining characteristic; the proof below uses two opposite Sylow `p`-subgroups.

## Proof

The group `G` is quasi-split (`finiteFieldQuasiSplit`), so it has a maximal split torus `A`
together with its torus centralizer
(`exists_maximalSplitTorus_with_torusCentralizer`). Choose a generic cocharacter `ν` of `A`; then
`-ν` is generic too. For both, the rational points of the unipotent group `U(±ν)` are Sylow
`p`-subgroups of `G(k)` (`genericUnipotentSylowOfTorusCentralizer`). A normal `p`-subgroup lies
in every Sylow `p`-subgroup (`IsPGroup.le_sylow_of_normal`), hence in `U(ν)(k) ∩ U(-ν)(k)`.
Since `U(-ν)` is the opposite unipotent group of the parabolic `P(ν) ⊇ U(ν)`, this
intersection is trivial (`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic`).
