# Upper-unipotent covariance of stabilized scalar Jacquet integrals

`Shahidi.HasJacquetIntegral m n ψ ℓ μ f z` (module `Shahidi/JacquetIntegral`) says that the
scalar Jacquet integral of `f` on `GL_(m+1+(n+1))(F)`, against the linear form `ℓ` and the
measure `μ` on the radical, stabilizes to `z`. This module proves that this stabilized
integral is covariant for the upper unipotent group. A Jacquet functional must have this
property.

## Results

- `matrix_exists_compact_openAddSubgroup`: over a nonarchimedean local field, every
  rectangular matrix lies in a compact open additive subgroup, a scaled copy of the
  integral matrices.
- `HasJacquetIntegral.rightTranslate_intertwiningUnipotent`: right translation by an
  element `n(y)` of the exchanged radical multiplies the stabilized integral by the radical
  character at `y`. Here `y` lies in a compact open additive subgroup, and `μ` is
  translation invariant.
- `rectangularConjHomeomorph` and `coe_rectangularConjHomeomorph`: the rectangular
  conjugation `a ↦ h₂⁻¹ a h₁` as an additive homeomorphism.
- `hasJacquetIntegral_exchangedDiagonal`: let `μ` be a Haar measure and `u₁`, `u₂` upper
  unipotent elements of the two diagonal blocks. If `ℓ(f(diag(u₁, u₂) g)) = w ℓ(f(g))` for
  all `g`, then right translation of `f` by the exchanged diagonal element
  `swapRank (diag(u₂, u₁))` multiplies the stabilized integral by `w`.
- `Whittaker.twoBlockHasJacquetIntegral_rightTranslate`: for a vector `f` of the two-block
  induction from `π₁ ⊗ π₂` and Whittaker functionals `ℓ₁`, `ℓ₂` of the blocks, the
  stabilized integral of `pairFunctional ℓ₁ ℓ₂` transforms under every upper unipotent `u`
  by the standard character `ψ(u)`.

## Origin

These are the covariance properties of Jacquet's integral used by Shahidi to define the
Whittaker functional `λ_χ^s` on induced representations (Shahidi 1984, printed page 72,
(0.2)).
The upper unipotent group is the product of the exchanged radical and the exchanged
diagonal unipotent blocks. The radical acts by translation in the integration variable.
The diagonal blocks act by the measure-preserving conjugation `rectangularConj`, through
the change of variables `HasStableIntegral.comp_continuousAddEquiv`.
