# Finite-dimensional spaces of functions stable under left translation

Let `G` be a topological group and `E` a finite-dimensional space of continuous complex functions
on `G` that is stable under the left translations `f ↦ f(g⁻¹ ·)` (`funLeftTranslate`, module
`NilradicalCoefficientSpace`). This module turns the left translation action of `G` on `E` into a
Fréchet representation on `ℂⁿ`, `n = dim E`, by means of the chosen basis of `E`. For a linear real
reductive group `R` it then reads off the data that a finite-dimensional `(𝔤_ℂ, K)`-module provides:
the representation of `K = R.maximalCompact` on `ℂⁿ` and the action of `𝔤_ℂ = R.complexLieAlgebra`
by derivatives along the one-parameter subgroups. Since `ℂⁿ` is finite-dimensional, every vector is
smooth and `K`-finite, so the Harish-Chandra space of this representation is all of `ℂⁿ`.

## Results

- `IsTranslationSpace E`: the members of `E` are continuous and `E` is stable under left
  translation.
- `finCoord E`: the coordinate isomorphism `E ≃ ℂⁿ` of the chosen basis
  (`Module.finBasis`); `continuous_finCoord` says it is continuous for the topology of pointwise
  convergence.
- `IsTranslationSpace.op g`: left translation by `g` as an endomorphism of `E`, with `op_mul`,
  `op_one`, and `continuous_op_apply` (the translates of a fixed member depend continuously on
  `g`, by continuity of the members and of multiplication in `G`).
- `IsTranslationSpace.action`: the action of `G` on `ℂⁿ` obtained by transport along `finCoord E`.
  `coe_finCoord_symm_action` says that the function with coordinates `action g v` is the left
  translate by `g` of the function with coordinates `v`.
  `isJointlyContinuous_action`: the action map `G × ℂⁿ → ℂⁿ` is jointly continuous; it is
  continuous in `g` for fixed `v`, and linear in `v` on a finite-dimensional space.
- `IsTranslationSpace.frechetRep`: this action as a `FrechetRepresentation` of `G` on `ℂⁿ`
  (`IsTranslationSpace.restrictScalars_fin_eq` identifies the real module structure on `ℂⁿ`
  restricted from `ℂ` with the product structure, as the Fréchet structure requires).

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`:

- `IsTranslationSpace.isAdmissibleLC`: the representation is admissible for `K`, since its space is
  finite-dimensional.
- `IsTranslationSpace.harishChandraSpace_eq_top` and `IsTranslationSpace.mem_smoothVectorsFrechet`:
  every vector of `ℂⁿ` is `K`-finite and smooth, so the Harish-Chandra space is everything
  (`IsTranslationSpace.topEquiv` is the resulting identification with `ℂⁿ`).
- `IsTranslationSpace.compactRep`: the representation of `K` on `ℂⁿ`, the restriction of the
  translation action.
- `IsTranslationSpace.lieRep`: the action of `𝔤_ℂ` on `ℂⁿ`, the Lie algebra action
  `harishChandraLieAction` (module `HarishChandraModuleExistsProof`) on the Harish-Chandra space,
  transported along `topEquiv`.
- `IsTranslationSpace.lieRep_one_tmul` and `IsTranslationSpace.hasLieDerivativeFrechet_lieRep`:
  `1 ⊗ X ∈ 𝔤_ℂ` acts by the derivative `lieDerivativeFrechet` along `t ↦ exp(tX)`, and every
  vector has this derivative.
