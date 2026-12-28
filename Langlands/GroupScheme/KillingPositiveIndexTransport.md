# The positive Killing index under isomorphism and extension of scalars

This module proves that `killingPositiveIndex` (module
`Langlands.GroupScheme.KottwitzSignProductFormulaStatement`) is unchanged by an isomorphism of
affine group schemes and by extension of scalars. Here `killingPositiveIndex G K φ` is the
positive index of inertia, read through `φ : K →+* ℝ`, of the Killing form of the tangent Lie
algebra `Additive (lieKernel G K)` of `G` with coefficients in the field `K`.

## Results

- `positiveInertiaIndex_congr φ e h` proves `positiveInertiaIndex φ B' = positiveInertiaIndex φ B`
  when a `K`-linear isomorphism `e : V ≃ₗ[K] V'` carries the bilinear form `B` to `B'`,
  meaning `B' (e x) (e y) = B x y`.
- `lieKernelLieEquivOfIso e K` turns an isomorphism `e : G ≅ G'` of affine group schemes over
  a field `k` into a Lie algebra equivalence
  `Additive (lieKernel G K) ≃ₗ⁅K⁆ Additive (lieKernel G' K)` for every commutative `k`-algebra `K`.
- `killingPositiveIndex_eq_of_iso e K φ` proves that isomorphic affine groups have the same
  positive Killing index, `killingPositiveIndex G K φ = killingPositiveIndex G' K φ`.
- `killingPositiveIndex_baseChangeField G K φ` compares an affine group `G` locally of finite
  type over `k` with its base change to a field `K` over `k`. Reading both indices through `K`
  gives `killingPositiveIndex (baseChangeField G K) K φ = killingPositiveIndex G K φ`.

## Proofs

`positiveInertiaIndex` is the supremum of the dimensions of subspaces on which the form, read
through `φ`, is positive definite. For `positiveInertiaIndex_congr` the two sets of dimensions
are equal. Indeed, a positive definite subspace `W` of `V'` has preimage `e⁻¹(W)` in `V` of the same
dimension (`LinearEquiv.finrank_map_eq`), positive definite for `B` because
`B (e⁻¹ u) (e⁻¹ u) = B' u u`, and conversely with `e`.

`lieKernelLieEquivOfIso` is built from the Lie algebra morphisms `Lie.targetMapLieHom` induced
by `e.hom` and `e.inv`. They are mutually inverse by the functoriality lemmas
`Lie.targetMapLieHom_comp` and `Lie.targetMapLieHom_id` (module
`Langlands.GroupScheme.Lie.AffineBracketFunctoriality`).

Both index equalities then follow from Mathlib's `LieAlgebra.killingForm_of_equiv_apply`, which
says that an equivalence of Lie algebras carries one Killing form to the other, together with
`positiveInertiaIndex_congr`. For `killingPositiveIndex_eq_of_iso` the equivalence is
`lieKernelLieEquivOfIso e K`. For `killingPositiveIndex_baseChangeField` it is the Library's
`Lie.kernelBaseChangeLieEquiv k K G` (module `Langlands.GroupScheme.Lie.BracketBaseChange`),
which identifies the tangent Lie algebra of `G_K` over `K` with that of `G` with coefficients in
`K`. Elaborating the last proof needs raised `maxHeartbeats` and `maxRecDepth` limits.
