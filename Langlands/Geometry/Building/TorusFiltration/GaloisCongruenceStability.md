# Galois stability at depth zero and under the congruence step

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F`, and `T` an
`F`-torus with unramified base change `Tₖ`. `MinimalCongruentGaloisStable F T hT r`
says that coefficient conjugation by every `σ ∈ Gal(K/F)` preserves the
subgroup `minimalCongruentPoints F Tₖ _ r` of `Tₖ(K)`. This file proves it at
depth zero and shows that it passes from depth `r` to depth `r + n`.

## Conjugate tori

`torusGaloisDescentIso F T σ` identifies the conjugate torus `Tₖ^σ`, the base
change of `Tₖ` along `Spec σ`, with `Tₖ`. It is the identification
`descentBaseChangeIso`, which exists because `Tₖ` comes from `F`.
`torusGaloisDescentIso_hom_fst` says that it commutes with the projections to
`T`. `torusGaloisDescentIso_map_baseChangeSection` then shows that changing
sections along `Spec σ` and applying the identification gives coefficient
conjugation by `σ`. `rationalConjugate_mem_map_torusGaloisDescentIso` is the form
used below: if the changed section of `x` lies in a subgroup `H` of `Tₖ^σ(K)`,
then the conjugate of `x` lies in the image of `H` in `Tₖ(K)`.

## Depth zero

`minimalCongruentGaloisStable_zero` proves stability at depth zero. The
subgroup at depth zero is the Iwahori subgroup `torusNormIwahori K L _ Tₖ` for the
splitting field `L` of `localTorusSplittingData`
(`minimalCongruentPoints_zero`, `connectedNeronModel_integralPoints`,
`localTorusFiltration_zero`). `baseChangeSection_mem_conjugate_torusNormIwahori`
moves the Iwahori subgroup along the square formed by `σ` and its conjugate
splitting field `unramifiedConjugateField F σ L`. That square preserves the
valuations, and the transport is `map_torusNormIwahori_le_fieldIso_square`.
`conjugateTorus_isSplitTorus` shows that the conjugate field splits `Tₖ^σ`.
Finally, `map_localTorusNormIwahori_le` maps the Iwahori subgroup of `Tₖ^σ` into
that of `Tₖ` along `torusGaloisDescentIso`, which allows a change of splitting
field.

## The congruence step

`minimalCongruentGaloisStable_add_one` shows that stability at depth `r` gives
stability at depth `r + 1`. `minimalCongruentConnectedModel` supplies a smooth
model `N` with integral points the subgroup at depth `r`. Stability is the
hypothesis of `IntegralModel.unramifiedSmoothModelDescent`, so `N` descends to
a smooth model `M` over `𝒪[F]` with `M.baseChangeUnramified` isomorphic to `N`.
The base change is smooth (`isSmooth_baseChange`). Its integral points are those
of `N`, so `minimalCongruentCongruence` identifies the subgroup at depth `r + 1`
with its first congruence subgroup. That subgroup is Galois stable by
`IntegralModel.rationalConjugate_mem_baseChangeUnramified_congruenceSubgroup_iff`.
`minimalCongruentGaloisStable_add_nat` iterates the step `n` times.

The route follows the proofs of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Corollary B.10.14 (printed p. 692 / PDF p. 723), and of
Remark B.10.15 in the corrections of 1 November 2024 (PDF p. 50).
