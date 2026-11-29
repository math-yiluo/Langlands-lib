# The Lie lattice of a congruence model

The theorem
`Langlands.GroupScheme.IntegralModel.congruenceModelLieLattice.{u}` proves
exactly
`Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeStatement.{u}`.
For a discrete valuation ring `R : Type u` with fraction field `K`, an affine
group scheme `G` over `K`, an integral model `M : IntegralModel R K G`, a
uniformizer `ϖ` (`hϖ : Irreducible ϖ`) and every `n : ℕ`, the Lie lattice of
the level-`n` congruence model is `𝔪ⁿ` times the Lie lattice of `M`:

`(M.congruenceModel hϖ n).lieLattice = (IsLocalRing.maximalIdeal R) ^ n • M.lieLattice`

inside the generic Lie algebra `GenericLie R G`. No hypothesis beyond those of
the statement is used; in particular smoothness of `M` is not needed.

This is Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*,
Lemma A.5.13(4), with the congruence model as the single dilatation of
Remark A.5.14, pp. 636–637 (PDF pp. 667–668)
(`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).

## Idea

Write `𝒢 = M.group` and `𝒢ₙ` for the level-`n` congruence model. An element of
the Lie module `M.LieModule` is an `R[ε]`-point of `𝒢` reducing to the identity
modulo `ε`. Since `R[ε]` is flat over `R` and `𝒢ₙ` is the dilatation of `𝒢`
along the identity of the fibre over `R/𝔪ⁿ`, such a point comes from a (unique)
point of `𝒢ₙ` exactly when its reduction modulo `𝔪ⁿ` is the identity. In
coordinates, the point is the identity derivation `δ` of the coordinate ring
of `𝒢` with values in `R`, and the reduction is trivial exactly when `δ` takes
values in `𝔪ⁿ = (ϖⁿ)`. Because `R` is a domain, dividing such a `δ` by `ϖⁿ`
keeps it additive, `R`-linear and Leibniz, so this says exactly that the point
is `ϖⁿ` times another Lie element. Hence the image of `Lie(𝒢ₙ)` in `Lie(𝒢)` is
`ϖⁿ • Lie(𝒢)`, and pushing this into the generic Lie algebra gives the lattice
identity.

## Implemented proof

The module imports `Langlands.GroupScheme.IntegralModel.CongruenceLieStatements`
(the statement), `Langlands.GroupScheme.Lie.AffineCoordinates` (coordinates and
identity derivations) and `Langlands.GroupScheme.IntegralModel.LieLatticeReduction`
(for `GenericLie.map_id`). All declarations below are in the namespace
`Langlands.GroupScheme.IntegralModel`.

### Test schemes

- `lieDualTest R` is the affine `R`-scheme `Spec R[ε]`, given as an object of
  `Over (Spec R)` via `algSpec`. The instances `lieDualTest_isAffine` and
  `lieDualTest_flat` record that it is affine and flat over `Spec R`
  (`R[ε] = R × R` is a free `R`-module).
- `baseUnitTest_isAffine` and `baseUnitTest_flat` record the same for
  `Spec R` itself as an `R`-scheme; they are used when testing that a lifted
  point lies in the Lie kernel.

### The lifting criterion on dual numbers

- `positiveCongruenceModelHom_cancel`: for a positive level `n` and a flat
  affine test `T`, composition with the structural homomorphism
  `M.positiveCongruenceModelHom hϖ n` from the positive congruence model to
  `𝒢` is injective on `T`-points. This is `affineDilatationHom_injective`
  applied to the dilatation defining `M.positiveCongruenceModel hϖ n`, using
  `ϖⁿ ≠ 0`.
- `congruenceTestReduction_eq_one_iff`: the reduction
  `M.congruenceTestReduction n T p` of a `T`-point `p` (its pullback along
  `congruenceBaseMap R n : Spec (R/𝔪ⁿ) ⟶ Spec R`) is the identity exactly when
  `p` and the identity point agree after precomposition with the first
  projection of the pullback `T ×_{Spec R} Spec (R/𝔪ⁿ)`. The proof compares
  the two pulled-back morphisms by `pullback.hom_ext`; their second components
  agree automatically.
- `lieDualTest_fst_eq_iff`: for the dual-number test, that pullback is
  identified with `Spec (R[ε] ⊗[R] R/𝔪ⁿ)` by Mathlib's `pullbackSpecIso`, under
  which the first projection becomes `Spec` of `includeLeft`
  (`pullbackSpecIso_inv_fst`). Hence agreement after the first projection is
  the same as agreement of the points after extending coefficients along
  `Algebra.TensorProduct.includeLeft : R[ε] → R[ε] ⊗[R] R/𝔪ⁿ`, that is, of
  their images under `Lie.affineMap`.
- `dualTensor_affineMap_eq_one_iff`: for `x` in the Lie kernel, the extension
  of `x` along `includeLeft` equals the extension of the identity exactly when
  every value of the identity derivation `Lie.kernelDerivationEquiv M.group x`
  lies in `𝔪ⁿ`. Both sides are compared through `Lie.pointCoordinates`, which
  is injective and natural in the coefficients
  (`Lie.pointCoordinates_naturality`, `Lie.pointCoordinates_one`). The
  coordinates of `x` are `origin + ε δ` (`Lie.pointCoordinates_kernel`). For
  one direction, the linear map `R[ε] ⊗[R] R/𝔪ⁿ → R/𝔪ⁿ`,
  `z ⊗ a ↦ z.snd · a` (built from `TrivSqZeroExt.sndHom` and
  `TensorProduct.lid`), sends `z ⊗ 1` to the class of the `ε`-coefficient of
  `z`, so equality forces each `δ c` to vanish modulo `𝔪ⁿ`. Conversely,
  `ε δ(c) ⊗ 1 = ε ⊗ δ(c) · 1 = 0` when `δ(c) ∈ 𝔪ⁿ`.
- `kernelDerivation_mem_pow_iff`: for a uniformizer `ϖ` and any `n : ℕ`, all
  values of `Lie.kernelDerivationEquiv M.group x` lie in `𝔪ⁿ` exactly when
  `Additive.ofMul x = ϖⁿ • y` for some `y : M.LieModule`. Here
  `maximalIdeal_pow_eq_span` rewrites `𝔪ⁿ` as the principal ideal `(ϖⁿ)`. If
  `δ c = d c · ϖⁿ` for all `c`, the function `d` is additive, `R`-linear and
  satisfies the Leibniz rule, since each identity holds after multiplying by
  the nonzero `ϖⁿ` and `R` is a domain; `Derivation.mk'` makes it a
  derivation `d'`. The element `y` corresponding to `d'` under
  `Lie.kernelDerivationEquiv` satisfies `ϖⁿ • y = x`, checked through the
  `R`-linear equivalence `Lie.kernelDerivationLinearEquiv`. The converse reads
  off `δ = ϖⁿ · δ_y` from the same linear equivalence.
- `congruenceTestReduction_dual_eq_one_iff` chains the four preceding
  equivalences: for `x : M.LieModule` and positive `n`, the reduction modulo
  `𝔪ⁿ` of the dual-number point of `x` is the identity exactly when
  `x = ϖⁿ • y` for some `y`.

### The image of the congruence Lie module

- `mem_range_positiveCongruenceTargetMap`: an element `x : M.LieModule` lies in
  the range of `Lie.targetMapLinear (M.positiveCongruenceModelHom hϖ n).hom R`,
  the map on Lie modules induced by the structural homomorphism, exactly when
  `x = ϖⁿ • y` for some `y`. By the previous item this is the condition that
  the reduction of `x` is trivial, and `positiveCongruenceModel_lift_iff`
  (applied to the flat affine test `lieDualTest R`) says that this holds
  exactly when the dual-number point of `x` lifts uniquely to the positive
  congruence model. An element in the range gives such a lift, unique by
  `positiveCongruenceModelHom_cancel`. Conversely, a lift `z` lies in the Lie
  kernel of the congruence model: its reduction modulo `ε` maps to the
  reduction of `x`, which is the identity (`Lie.reduction_comp_hom`), so by
  `positiveCongruenceModelHom_cancel` on the trivial test `Spec R` the
  reduction of `z` is the identity. Then `z` is a preimage of `x`.
- `positiveCongruenceModel_lieLattice` is the lattice identity at a positive
  level `n`. Both lattices are ranges of the injective maps `lieMap`. After
  rewriting `𝔪ⁿ` as `(ϖⁿ)` (`maximalIdeal_pow_eq_span`) and the ideal action
  as the pointwise action of `ϖⁿ` (`Submodule.ideal_span_singleton_smul`,
  `Submodule.mem_smul_pointwise_iff_exists`), it remains to see that an element
  of `GenericLie R G` is `(M.positiveCongruenceModel hϖ n).lieMap X` for some
  `X` exactly when it is `ϖⁿ • M.lieMap y` for some `y`. The naturality
  `Hom.lieMap_naturality` of `lieMap` for the structural homomorphism, whose
  generic fibre is the identity of `G` (so the generic map is the identity by
  `GenericLie.map_id`), gives
  `(M.positiveCongruenceModel hϖ n).lieMap X = M.lieMap (targetMap X)`, and
  `mem_range_positiveCongruenceTargetMap` identifies the possible values of
  `targetMap X` with the multiples `ϖⁿ • y`.

### The statement

`IntegralModel.congruenceModelLieLattice` introduces the data and splits on
`n`. For `n = 0`, `congruenceModel_zero` says the congruence model is `M`
itself, and `𝔪⁰ • L = ⊤ • L = L` (`pow_zero`, `Ideal.one_eq_top`,
`Submodule.top_smul`). For `n = k + 1`, `congruenceModel_coe_pnat` identifies
the congruence model with the positive congruence model at the level
`k + 1 : ℕ+`, and `positiveCongruenceModel_lieLattice` applies.

The module raises `maxHeartbeats` to 600000 and `synthInstance.maxHeartbeats`
to 100000, the same limits as the statement module.
