# Induction in stages for archimedean block induction: exactness

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, proves the
exactness of induction in stages in the form needed for images of induced maps
(`exists_stageMap_lift`). `F = ℝ` or `ℂ` (any `RCLike` field), `K = unitaryCompact F N`
(`O(N)` or `U(N)`) and `K_n = unitaryCompact F n`.

Notation as in `StageMembership.md` and `StageRestriction.md`: `C` is a block shape of `N`,
`D` a refinement, `slice C z f g` the slice along `C`, and `s|_i - z_i` the parameter
`a ↦ s(i, a) - z_i` of `D i`.

## Product spans

- `leviSpan_eq_prodSpan`: the span `LeviTensor.leviSpan U` of the module `LeviTensor` is
  `RealLeviProducts.prodSpan U`.
- `partialApply_mem_prodSpan`: applying in one variable a map that preserves the factor space
  preserves the span of products (`StageTensor.partialApply_prod` and
  `StageTensor.prodSpan_induction`).

## Functions described by their slices

`IsSliceClass z Z f` says that `f` is smooth, `K`-finite, left invariant under the unipotent
radical of `C`, and that its slices along `C` at unitary points lie in the span of products of
spaces `Z_i` of functions on `GL_{n_i}(F)`. `translatesSpan f` is the span of the right
`K`-translates of `f`; it is stable under `K` (`translatesSpan_stable`), contains `f`
(`self_mem_translatesSpan`), consists of smooth functions when `f` is smooth
(`smooth_of_mem_translatesSpan`), and the slices at `1` of its functions lie in the span of
products of the `Z_i` when those of `f` at unitary points do
(`slice_one_mem_of_mem_translatesSpan`).

- `IsSliceClass.rightTranslation`: the class is stable under right translation by `K`.
- `rightDerivative_add_dir`: `R(X + Y) f = R(X) f + R(Y) f`.
- `IsSliceClass.slice_one_rightDerivative_mem`: if the `Z_i` consist of smooth functions and are
  stable under right derivatives, then for `f` in the class and every direction `Y` the slice
  at `1` of `R(Y) f` lies in the span of products of the `Z_i`. Proof: write
  `Y = (Y - c) + c` with `c = LeviTensor.compactPart C Y` skew-Hermitian and `Y - c` block upper
  triangular (`LeviTensor.blockTriangular_sub_compactPart`). Since `exp(t c) ∈ K`, `R(c) f` lies
  in the finite-dimensional space `translatesSpan f` (`LeviTensor.hasDerivAt_linear_translate`).
  For the block upper triangular part, `ι(m) exp(t(Y - c))` lies in the parabolic with Levi
  component `m μ(t)` (`LeviTensor.leviExpCurve`), so
  `f(ι(m) exp(t(Y - c))) = χ(m μ(t)) · slice C z f 1 (m μ(t))`
  (`apply_parabolic_mul_of_unipotent`), and `LeviTensor.hasDerivAt_inducingCharacter_mul`
  computes the derivative: the slice at `1` of `R(Y - c) f` is
  `c₀ · slice C z f 1 + ∑_i (D_i)_{(i)} slice C z f 1`, with `D_i` the right derivative along the
  `i`-th diagonal block of `Y - c` on `Z_i` (`LeviTensor.exists_linear_rightDerivative`) applied
  in the variable `i`.
- `IsSliceClass.derivative`, `IsSliceClass.iteratedDerivative`: the class is stable under right
  derivatives. The slice of `R(X) f` at `κ` is the slice at `1` of `R(κ X κ⁻¹)` of the right
  translate of `f` by `κ` (`rightTranslation_rightDerivative`); `K`-finiteness is
  `rightDerivative_mem_kFiniteVectors` for `translatesSpan f`, and left invariance is
  `LeviTensor.rightDerivative_invariant`.
- `eq_stageMap_id`, `isSliceEquivariant_id`: a function left invariant under the unipotent
  radical of `C` is `stageMap C z id` of itself.
- `IsSliceClass.mem_inducedKFinite`: if `Z_i = I_{D_i}(π_i, s|_i - z_i)`, every function of the
  class is a `K`-finite function of `I_{C.flatten D}(π, s)`. All iterated right derivatives lie
  in the class, and each is covariant for the flattened shape: left invariance under the
  flattened unipotent radical is `stageMap_unipotent` for `L = id` (the functions of the block
  inductions are left invariant under the unipotent radicals of the `D_i`,
  `prodSpan_apply_map`), and the flattened slices are given by `slice_flatten_stageMap` and
  `flatten_slice_mem_leviProduct` (`StageMembership.lean`).

## Equivariant sections over compact groups

- `exists_equivariant_section`: a surjective intertwining map `p : V → W` between
  finite-dimensional representations of a compact group `G` with continuous matrix
  coefficients has an intertwining section `s` with `p ∘ s = id`. Proof: average a linear
  section `s₀` over the Haar probability measure `μ` (`Measure.haarMeasure` of the whole group):
  `s(w) = ∫ ρ_V(g) s₀(ρ_W(g)⁻¹ w) dμ(g)`, computed in the norms transported from coordinates
  (`coordinateNormedAddCommGroup`, `coordinateNormedSpace` of the module
  `UnitaryFiniteAveraging`). Left invariance of `μ` (`integral_mul_left_eq_self`) gives the
  intertwining property, and `p(s(w)) = ∫ w dμ = w`.
- `isCompact_unitaryCompact'`, `compactSpace_unitaryCompact'`: `K_n` is compact
  (`Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup`).
- `compactTranslation n` is right translation by `K_n` on functions on `GL_n(F)`, and
  `continuous_coeff_compactTranslation`: on a finite-dimensional stable space of continuous
  functions its matrix coefficients are continuous (by `RealLeviProducts.exists_interp`, every
  function of the space is a combination of its values at finitely many points).
- `exists_block_section`: let `Z` be a space of continuous `K_n`-finite functions stable under
  `K_n`, `A` a map commuting with right translation by `K_n` on `Z`, `V` a finite-dimensional
  `K_n`-stable space, and `T` a map commuting with right translation by `K_n` on `V` with
  continuous values in `A(Z)`. Then some linear `σ` sends `V` into `Z`, commutes with right
  translation by `K_n` on `V`, and satisfies `A ∘ σ = T` on `V`. Proof: preimages in `Z` of a
  basis of `T(V)` span, with their `K_n`-translates, a finite-dimensional stable space `U`; the
  restriction of `A` to `U ∩ A⁻¹(T(V))` is a surjective intertwining map onto `T(V)`, and
  `exists_equivariant_section` applies.

## Exactness

- `stageMap_congr`: induced maps only depend on the values of `L` on the slices at unitary
  points.
- `exists_stageMap_lift`: let `J` be blocks of `C`, `D` a refinement with blocks `π`, `A_i` maps
  commuting with right translation by `K_{n_i}` on the `K`-finite functions of
  `I_{D_i}(π_i, s|_i - t_i)`, and `T_i` maps commuting with right translation by `K_{n_i}` on the
  `K`-finite functions of `J_i`, with continuous values in the image under `A_i` of those
  `K`-finite functions. Then for every `K`-finite `h ∈ I(J, t)` there is a `K`-finite
  `f ∈ I_{C.flatten D}(π, s)` with `stageMap C t (⊗_i A_i) f = stageMap C t (⊗_i T_i) h`.
  Proof: the slices of `h` at unitary points lie in the finite-dimensional space `Y` of slices
  at `1` of `translatesSpan h`, which lies in the span of products of the `K`-finite functions
  of the `J_i` and is stable under right translation by compact Levi elements. The partial
  functions of the elements of `Y` in the variable `i` span a finite-dimensional
  `K_{n_i}`-stable space `P_i` of `K`-finite functions of `J_i`
  (`exists_finiteDimensional_partialSpan`), and `Y` lies in the span of products of the `P_i`
  (`RealLeviProducts.mem_prodSpan`). With sections `σ_i` from `exists_block_section`,
  `f = stageMap C t (⊗_i σ_i) h` lies in the class `IsSliceClass` for the block inductions
  (`contMDiff_stageMap`, `stageMap_mem_kFiniteVectors`, `stageMap_unipotent_coarse`,
  `slice_stageMap_of_compact`), hence in `I_{C.flatten D}(π, s)`, and
  `stageMap C t (⊗_i A_i) f = stageMap C t (⊗_i (A_i ∘ σ_i)) h = stageMap C t (⊗_i T_i) h`
  (`stageMap_comp`, `stageMap_congr`).

Exactness of parabolic induction is standard (Moeglin–Waldspurger 1989, Chapter I, use it for
the images of induced operators); this file proves the form needed for the archimedean block
induction of `Archimedean/Basic.lean`.
