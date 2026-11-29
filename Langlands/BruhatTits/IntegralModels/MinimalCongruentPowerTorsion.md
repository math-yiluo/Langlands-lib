# `p`-power torsion of `G(K)ᵐᶜ_{x,r}` modulo `G(K)ᵐᶜ_{x,r+1}`

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentPowerTorsion`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`
with residue field `κ` (algebraically closed, of prime characteristic `p = ringChar κ`), and
`B` building data of an affine group `H` over `K` with torus centralizer (`hT`).
`B.minimalCongruentMoyPrasad hT x r` is `G(K)ᵐᶜ_{x,r}`. `MultipliableRootBlockModelStatement`
(module `MinimalCongruentFactorModels`) is the block-model input for multipliable roots, used
here through the congruence statement `unramifiedMoyPrasadCongruence_of_multipliableBlocks`.

This is the group-theoretic input of Kaletha–Prasad, *Bruhat–Tits theory: a new approach*
(2023), Corollary 8.5.12(2) in the form used here: elements of positive depth have `p`-power
images in the special fibre.

## Statements

- `exists_pow_prime_pow_mul_mul_eq_one`: in a group with a normal subgroup `R` all of whose
  elements have `p`-power order, `a z b` has `p`-power order when `a, b ∈ R` and `z` has
  `p`-power order.
- `connectedSpace_specialFibre_of_geometricallyConnected`: a model whose structure morphism is
  geometrically connected has connected special fibre.
- `fixedFieldResidueChar_prime`: the residue characteristic of `𝒪` is prime.
- `IsUnipotentRadical.range_normal`: the rational points of a unipotent radical form a normal
  subgroup.
- `IsUnipotentRadical.exists_pow_prime_pow_eq_one`: over a perfect field of characteristic
  `p`, the rational points of a unipotent radical (of an affine group) have `p`-power order.
- `geometricallyConnected_of_hasConnectedFibres`: a smooth model with connected fibres is
  geometrically connected.
- `exists_pow_mem_minimalCongruentMoyPrasad_add_one`: assuming
  `MultipliableRootBlockModelStatement`, for `r > 0` every `g ∈ G(K)ᵐᶜ_{x,r}` has a power
  `g^{p^N}` in `G(K)ᵐᶜ_{x,r+1}`.

## Implemented proof

The group lemma passes to the quotient by `R`, where `a z b` becomes `z`. The connectedness
statements apply the definition of geometric connectedness to the special-fibre pullback and,
fibre by fibre, `GroupScheme.geometricallyConnected_of_connected` to the residue fibres (the
same argument as a private lemma of the module `UnramifiedSingletonRadicalGeneration`). The
radical lemmas use the normality field of `IsUnipotentRadical` on rational points and
`IsUnipotent.exists_pow_prime_pow_eq_one` (module `Unipotent.PrimePowerPoints`).

For the main statement, let `𝒢₀` be the depth-zero model of `x`: the neutral model given by
`exists_unramifiedParahoricModel_of_torusInputs`, smooth with integral points
`H(K)⁰ ∩ fixer(x) = G(K)ᵐᶜ_{x,0}` and connected fibres
(`unramifiedSingletonZeroFixer_hasConnectedFibres`). Its special fibre has a unipotent radical
`R` (`unipotentRadicalExistence`), and by
`unramifiedSingletonRadicalRootCentralizerGeneration` the preimage of `R(κ)` contains every
positive root fixer `U_{a,x,0+}`, hence every `U_{a,x,r}` with `r > 0`
(`rootFixerPlus_singleton`, `filtration_le_filtrationPlus`) and both sign spans at depth `r`.
By `minimalCongruentMoyPrasad_eq_negative_image_positive`, `g = n · z · q` with `n`, `q` in the
sign spans and `z` in the image of `T(K)ᵐᶜ_r`. The torus element is the image of an integral
point of a torus factor model with unipotent special fibre
(`exists_minimalCongruentTorusFactorModel_unipotent`), mapped to `𝒢₀` by smooth extension;
its reduction therefore has `p`-power order. The group lemma gives `red(g)^{p^{N₁}} = 1`, so
`g^{p^{N₁}}` lies in the first congruence subgroup of `𝒢₀`, and
`pow_pow_mem_congruenceSubgroupAt` puts `g^{p^{N₁ + ⌈r⌉}}` in its `(1 + ⌈r⌉)`-th congruence
subgroup, which is `G(K)ᵐᶜ_{x,1+⌈r⌉} ⊆ G(K)ᵐᶜ_{x,r+1}` by the congruence statement at depth
zero.
