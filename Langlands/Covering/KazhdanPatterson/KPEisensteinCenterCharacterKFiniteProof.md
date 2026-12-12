# Proof of the infinitesimal character on compact-finite Kazhdan–Patterson sections

`kpEisensteinCenterCharacterKFinite` proves
[`KPEisensteinCenterCharacterKFiniteStatement`](KPEisensteinCenterCharacterKFinite.md) at
universes `u` and `w` for the number field and coefficient group.

The center character comes from the action on the flat inducing family in
`KPEisensteinFlatCenterCharacter`. The convergence chamber is the one in Kazhdan–Patterson,
*Metaplectic forms*, §II.1, pp. 107–109, with consecutive differences of `λ + Re ν` greater
than `1`. Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, Theorem
2.3(1) and the corollary at the end of §8.6, give the linear-group model for the Fréchet
continuation with compact-finite sections. The Lean proof uses the finite-cover continuation
`coverEisensteinMeromorphicContinuation`.

## Proof

The proof chooses one entire `χ` for each `z` from
`exists_differentiable_kpEisensteinSeries_centerInclusion` before fixing a continuation `Eis` or
a section `f`. In the shifted dominant chamber, this lemma and the defining chamber agreement
of `Eis` give the eigen-identity for `Eis ν f`. For each compact-finite `f`,
`kpCoverFrechetContinuationKFiniteReduction` applies `coverEisensteinMeromorphicContinuation`
at the universe `max u w` of the cover. This gives a local Fréchet-valued representative of
`Eis ν f` near each parameter for a closed matrix realization of `GL_r` and its smooth
atlas.

`envelopingDerivative_eq_of_frechet` propagates the chamber identity to `U` with
`coverUniformGrowthTaylor`. It continues the identity for each local holomorphic numerator
by the identity theorem, then recovers the value at each regular parameter from a Taylor
coefficient along a complex line. The proof of this propagation is described in
[`KPEisensteinCenterCharacterReduction.md`](KPEisensteinCenterCharacterReduction.md).
