# Characters of order `p` of finite `p`-groups and of pro-`p` groups

Module `Langlands.GroupTheory.ProPCharacters` (namespace `Langlands.ProP`). It collects
elementary facts used to compare a pro-`p` group with its continuous `𝔽_p`-characters, the
characters being homomorphisms to `Multiplicative (ZMod p)`. The pro-`p` hypothesis is stated
directly, as "every quotient by an open normal subgroup is a `p`-group", so that the results apply
to any group with this property and not only to one predicate for pro-`p` groups.

Katz, *Local-to-global extensions of representations of fundamental groups* (Ann. Inst.
Fourier 36 (1986)), (2.3.7), p. 96, states that a map of free pro-`p` groups is surjective
(respectively an isomorphism) exactly when it induces an injection (respectively a bijection) on
`H¹(-, 𝔽_p)`, and attributes the criterion to Shatz, *Profinite groups, arithmetic, and
geometry*, Chapter III, Proposition 23. The main statement of this module supplies the step from
injectivity on characters to surjectivity, by a finite-quotient argument: a proper closed
subgroup of a pro-`p` group stays proper in a finite quotient, and there it lies in a maximal
subgroup, which has index `p`.

## Homomorphisms with open kernel

For a topological group `G`:

- `isLocallyConstant_of_isOpen_ker`: a homomorphism `ψ : G →* A` to any group whose kernel is
  open is locally constant. Each nonempty fibre `ψ ⁻¹' {ψ g}` is the left translate
  `g • ψ.ker`, hence open.
- `continuous_of_isOpen_ker`: such a homomorphism is continuous for every topology on `A`.
- `isOpen_ker_of_continuous`: conversely a continuous homomorphism to a discrete group has open
  kernel, the preimage of the open point `1` (this needs only a topological space on `G`).

## Finite `p`-groups

`nat_card_multiplicative_zmod`: `Multiplicative (ZMod p)` has `p` elements.

`exists_surjective_le_ker`: for a prime `p`, a finite `p`-group `Q` and a subgroup `S ≠ ⊤`
of `Q`, there is a surjective homomorphism `χ : Q →* Multiplicative (ZMod p)` with
`S ≤ χ.ker`.

Proof. In the finite lattice of subgroups, `S` lies in a maximal subgroup `M`
(`eq_top_or_exists_le_coatom`). A finite `p`-group is nilpotent (`IsPGroup.isNilpotent`), so it
satisfies the normalizer condition and its maximal subgroups are normal
(`Subgroup.NormalizerCondition.normal_of_coatom`) of index `p`
(`IsPGroup.isCoatom_iff_index_eq_prime`). The quotient `Q ⧸ M` has prime order `p`, so it is
isomorphic to `Multiplicative (ZMod p)` (`mulEquivOfPrimeCardEq`); the composite of the quotient
map with this isomorphism is the required `χ`.

## Compact zero-dimensional groups

Here `G` is a compact topological group with `ZeroDimensionalSpace G` (for example a profinite
group).

`exists_openNormalSubgroup_notMem_sup`: if `S` is a closed subgroup and `g ∉ S`, there is an
open normal subgroup `N` with `g ∉ N ⊔ S`. The complement of the closed coset `g • S` is an open
neighbourhood of `1`, so it contains an open normal subgroup `N`
(`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`); if `g = n * s` with `n ∈ N` and
`s ∈ S`, then `n = g * s⁻¹ ∈ g • S`, a contradiction.

`exists_ne_one_le_ker`: assume every quotient `G ⧸ U` by an open normal subgroup `U` is a
`p`-group. Then every closed subgroup `S ≠ ⊤` lies in the kernel of a homomorphism
`χ : G →* Multiplicative (ZMod p)` with `χ ≠ 1` and open kernel.

Proof. Pick `g ∉ S` and `N` as in the previous statement. The image of `N ⊔ S` in the finite
`p`-group `G ⧸ N` does not contain the class of `g`, so it is a proper subgroup; the previous
section gives a surjective character of `G ⧸ N` killing it. Its composite with `G → G ⧸ N` is
nontrivial (its image contains `ofAdd 1 ≠ 1`), kills `S`, and its kernel contains the open
subgroup `N`, so it is open (`Subgroup.isOpen_mono`).
