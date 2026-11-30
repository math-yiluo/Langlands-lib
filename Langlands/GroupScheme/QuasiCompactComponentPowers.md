# Powers of rational points in the identity component of a quasi-compact field group

Let `G` be a group scheme over a field `k`. The module
`Langlands.GroupScheme.QuasiCompactComponentPowers` shows the following when `G` is smooth
and quasi-compact over `k`. A fixed positive power of every rational point of `G` factors
through any open subgroup, in particular through the identity component.

## Contents

- `finite_connectedComponents_of_quasiCompact`: if `G` is locally of finite type and
  quasi-compact over `k`, its underlying space has finitely many connected components. The
  space is compact and locally Noetherian. Its connected components are open
  (`locallyNoetherianConnectedComponentOpen_proof`), so the component space is compact and
  discrete.
- `finite_componentPointQuotient_of_quasiCompact`: under the same hypotheses, the
  rational-point component quotient `ComponentPointQuotient G` is finite. It embeds into the
  connected components by `componentPointEmbedding`.
- `exists_pos_pow_mem_rationalIdentityKernel`: under the same hypotheses, there is an
  `e > 0` with `x ^ e ∈ rationalIdentityKernel G` for every rational point `x`. Take `e` to
  be the order of the finite quotient.
- `exists_lift_of_mem_rationalIdentityKernel` assumes `G` smooth and `i : H ⟶ G` a
  homomorphism whose underlying morphism is an open immersion. A rational point in the
  rational identity kernel factors through `i`. Its point lies in the connected component
  of the identity, which lies in the range of `i`
  (`RelativeIdentityComponent.identitySet_subset_range_of_open`). The lift is
  `FiniteEtaleImage.liftOver`.
- `exists_pos_pow_lift_of_isOpenImmersion`: for `G` smooth and quasi-compact over `k` and
  `i` as above, there is an `e > 0` such that `x ^ e` factors through `i` for every rational
  point `x`.

## Provenance

This is the finiteness of the component group `π₀(G) = G/G⁰` of a group of finite type
over a field, applied to rational points. The finite component quotient gives the exponent
bound `e` used in the rational proof of SGA 7 I, Exposé IX, Proposition 2.2.5 in
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`. There, `e` becomes
invertible after tensoring with `ℚ_ℓ`, which identifies the rational Tate modules of the
geometric special fibre of the Néron model and of its identity component. The source
compares integral Tate modules instead, using compatible families of `ℓ`-power torsion
sections. Each member `x_ν` of such a family is infinitely divisible by `ℓ`, so its value
at the special point is an infinitely `ℓ`-divisible element of `A_o(k)`, hence lies in
`A_o^o(k)`. Source: transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, proof of
Proposition 2.2.5. The module `Langlands.GroupScheme.ComponentPointQuotient` proves this
finiteness for affine groups. Here quasi-compactness replaces affineness.
