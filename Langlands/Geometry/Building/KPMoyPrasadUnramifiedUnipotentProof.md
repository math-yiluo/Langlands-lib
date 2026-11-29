# KP Corollary 8.5.12(2) at constant positive depth over the maximal unramified integers

Module `Langlands.Geometry.Building.KPMoyPrasadUnramifiedUnipotentProof`.
All declarations are at an arbitrary universe `u`.

## Statements

- `unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks`: the proposition
  `MultipliableRootBlockModelStatement` (module `MinimalCongruentFactorModels`, the block
  models of multipliable roots with their congruence subgroups) implies
  `UnramifiedMoyPrasadUnipotentFibreStatement` (module `KPMoyPrasadUnramifiedModelStatements`),
  Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Corollary 8.5.12(2) at the
  constant depth `r > 0`: for every smooth model `M` of `H` over `𝒪 = fixedFieldIntegers F`
  with `M(𝒪) = G(K)ᵐᶜ_{x,r}`, the special fibre of `M` is unipotent.
- `unramifiedMoyPrasadUnipotentFibre : UnramifiedMoyPrasadUnipotentFibreStatement`, the
  unconditional form: the previous theorem applied to `multipliableRootBlockModel` (module
  `MultipliableRootBlockModels`), which proves `MultipliableRootBlockModelStatement`.

## Implemented proof

The residue field `κ` of `𝒪` is algebraically closed of prime characteristic `p`
(`fixedFieldResidueIsAlgClosure`, `fixedFieldResidueChar_prime`), and the special fibre of `M`
is smooth and affine. By `isUnipotent_of_forall_pow_prime_pow_eq_one` (module
`Unipotent.PrimePowerPoints`) it suffices that every rational point of the special fibre has
`p`-power order. Since `𝒪` is Henselian and `M` smooth, every such point is the reduction of an
integral section `g` (`reduction_surjective`), whose generic point lies in
`G(K)ᵐᶜ_{x,r}`. By `exists_pow_mem_minimalCongruentMoyPrasad_add_one` (module
`MinimalCongruentPowerTorsion`) some power `g^{p^N}` has generic point in
`G(K)ᵐᶜ_{x,r+1}`, which is the first congruence subgroup of `M` by
`unramifiedMoyPrasadCongruence_of_multipliableBlocks`. Integral sections are determined by
their generic points (`integralPointMap_injective`), so `g^{p^N}` reduces to the identity.
