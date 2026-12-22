# Proof that the value of `Δ_III₁` is unique

Module `Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof`. It proves
`DeltaIIIOneValueEqStatement` of `Langlands.Endoscopy.TransferFactor.InvariantUniqueness`. The
theorem is `deltaIIIOneValueEq`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
definition (3.4), p. 26. LS do not prove that `inv(γ_H, γ_G)` is well defined; the argument
below is the standard one.

## Lemmas on `T_sc`

`T_sc` is `subgroupIntersection (a.covering ≫ a.derivedInclusion) a.inclusion`, the fibre
product of `G_sc → G` and `T → G`.

* `scTorusPoints_injective`: `T_sc(K) → G_sc(K)` is injective. Through
  `subgroupIntersectionPointsEquiv`, a point of `T_sc(K)` is a pair of points of `G_sc(K)` and
  `T(K)` with the same image in `G(K)`. The second component is determined by the first, because
  `T → G` is a closed immersion (part of `IsMaximalTorus`), hence a monomorphism.
* `exists_scTorusPoints_eq`: a point of `G_sc(K)` whose image in `G(K)` lies in the image of
  `T(K)` comes from `T_sc(K)`, by the same equivalence.
* `scTorusPoints_smul`: `T_sc(K) → G_sc(K)` commutes with the action of `Aut(K/F)`, which acts
  on both by precomposition.

## `inv(γ_H, γ_G)` does not depend on `h`

`isInvariantClass_unique` assumes `CentralizerLeTorus F K a γT`. Let `c` and `c'` satisfy
`IsInvariantClass`, with cocycles `z`, `z'` and conjugating elements `h`, `h'`. Then
`π(h γ_G h⁻¹) = γ_T = π(h' γ_G h'⁻¹)`, where `π` is `G_sc(K) → G(K)`. A computation in the group
`G(K)` (`group`) shows that `π(h' h⁻¹)` commutes with `γ_T`. By the hypothesis it lies in `T(K)`,
so `h' h⁻¹ = s` for some `s ∈ T_sc(K)`. Then in `G_sc(K)`

`z'(σ) = h' σ(h')⁻¹ = s h σ(h)⁻¹ σ(s)⁻¹ = s z(σ) σ(s)⁻¹`.

By injectivity of `T_sc(K) → G_sc(K)` the same identity holds in `T_sc(K)`. So `z'` and `z` are
twisted-conjugate by `s⁻¹`, and their classes `lcClass` in `H¹` are equal (`Quotient.sound`).

## Values of `Δ_III₁`

`isDeltaIIIOneValue_unique`: let `v` and `v'` satisfy `IsDeltaIIIOneValue`, with classes `c`,
`c'` and fixed duals `κ`, `κ'`. Both `κ` and `κ'` are the restriction of `s_T`, so `κ = κ'`.
Also `c = c'` by `isInvariantClass_unique`. The pairing `HasTorusValue F K a.scTorus κ c` has
exactly one value (`existsUnique_hasTorusValue`, which uses that `T_sc` is a torus,
`a.scPreimage_isTorus`). So `v⁻¹ = v'⁻¹`, and `v = v'`.

`deltaIIIOneValueEq`: given a value `v`, `deltaIIIOne` is also a value
(`isDeltaIIIOneValue_deltaIIIOne`), and the two are equal by `isDeltaIIIOneValue_unique`.
