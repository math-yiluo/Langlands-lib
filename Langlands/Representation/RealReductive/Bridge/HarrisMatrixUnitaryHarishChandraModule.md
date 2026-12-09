# The Harish-Chandra module of a Harris matrix realization of `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule`,
namespace `Langlands.RealReductive`.

A Harris matrix realization `T : HarrisMatrixRealRepresentation n Unit ()` (module
`Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket`) consists of a continuous irreducible
admissible Hilbert action `T.action` of `U(n - 1, 1)` and a complex Lie action `T.lie` of the
matrix Lie algebra `HarrisUnitaryLieAlgebra n Unit` on the finite vectors of the matrix compact
action. The field `T.isGKModule` makes this pair a `(𝔤, K)`-module for
`harrisUnitaryStabilizerPair n Unit ()`. The field `T.differentiates` says that `T.lie Y x` is the
derivative at `0` of `t ↦ T.action (exp (t Y)) x` for `Y` in the real form.

The general results on discrete series (for example, the lowest `K`-type theorem
`DiscreteSeriesLowestKTypeStatement`) are stated for a real reductive group `R` of inner type
with connected `⁰G`. They concern a Hilbert representation of `⁰G`, its Harish-Chandra space
`harishChandraSpace` (the smooth `K`-finite vectors) and actions `(ρ, dπ)` that satisfy
`IsHarishChandraModuleOf`. This module supplies these data for `U(n - 1, 1)`, which is the linear
real reductive group `clozelNoncompactUnitary n` of the module
`Langlands.Representation.RealReductive.Instances.Unitary`, and its group
`R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`.
Throughout, `𝕄` is the ambient algebra `Unit → Matrix (Fin n) (Fin n) ℂ`, `G` is the carrier
`(ClozelRealPlace.noncompactInvolution n).unitary` (by definition also
`HarrisUnitaryGroup n Unit ()`), and `Vfin T` is the space of finite vectors of
`harrisMatrixCompactAction n Unit () T.action`.

## The group

- `clozelNoncompactUnitary_isInnerType n`: `U(n - 1, 1)` has inner type. This is
  `connectedRealPointsInnerType` applied to `clozelNoncompactUnitaryConnectedRealPoints n`.
- `connectedSpace_harrisMatrixNoncompactUnitary n`: `G` is connected. Every `g` is joined to `1` by
  a continuous curve (`exists_pi_signatureUnitary_curve`).
- `connectedSpace_harrisMatrixNoncompactUnitary_zeroGroup n`: `⁰G` is connected, as the continuous
  image of `G` under `clozelNoncompactUnitaryZeroGroupEquiv n`.

## Lie algebra and exponential

- `harrisUnitaryExpCurve_val`, `exp_unitMatrix_apply` and `coe_harrisUnitaryExpCurve`: the matrix
  exponential curve `harrisUnitaryExpCurve Y hY t` has underlying element `exp (t • Y)` in `𝕄`.
  The exponential of `𝕄` is computed entrywise at the single index, using `Pi.tsum_apply` on
  the exponential series.
- `mem_zeroReductive_lieAlgebra_iff n X`: `X ∈ R₀.lieAlgebra` exactly when
  `HarrisUnitaryLieAlgebra.mk X` lies in the real form `harrisUnitaryRealForm n Unit ()`, that
  is `X + σ X = 0` for the involution `σ = harrisArchimedeanInvolution n Unit ()`. Forward: the
  curve `t ↦ exp (t • X)` lies in `G`, so `exp (t • X) · exp (t • σ X) = 1` for all `t`
  (`involution_apply_exp`). Differentiating at `0` gives `X + σ X = 0`. Backward: the matrix
  exponential curve is a curve in `G`, and `G = ⁰G`.
- `harrisUnitaryExpCurve_zero`: the curve passes through `1` at `t = 0`.
- `zeroReductive_exp_smul n X t`: the exponential `R₀.exp (t • X)` of `⁰G` is the matrix
  exponential curve of `X`. Both have underlying element `exp (t • X)` (`coe_toUnits_exp`).

## The representation of `⁰G` and its Harish-Chandra space

- `harrisMatrixZeroRepresentation T`: the `HilbertRepresentation` of `⁰G` on `T.Space` given by
  `T.action` restricted to `⁰G`. Its joint continuity comes from `T.continuous_action`.
  `harrisMatrixZeroRepresentation_action` (simp) records the action.
- `mem_kFiniteVectors_zeroReductive_iff T v`: `v` is `K`-finite for `R₀.maximalCompact` exactly
  when `v ∈ Vfin T`. By `RealReductiveGroup.zeroReductive_maximalCompact`, the maximal compact
  subgroup of `R₀` is that of `U(n - 1, 1)` viewed in `⁰G`. Both orbits are therefore the same
  set, and `mem_kFiniteVectors_clozelNoncompactUnitary_iff` applies.
- `hasLieDerivativeFrechet_harrisMatrixZero T X x`: for `X ∈ R₀.lieAlgebra` and `x ∈ Vfin T`,
  the difference quotients `t⁻¹ (π(exp (t X)) x - x)` tend to `T.lie (mk X) x`. This is
  `T.differentiates` rewritten by `zeroReductive_exp_smul` and `hasDerivAt_iff_tendsto_slope`.
- `iteratedLieDerivativeFrechet_harrisMatrixZero T Xs x`: the iterated derivative of
  `x ∈ Vfin T` along a word `Xs` is the iterated action of `T.lie` on `x`. The proof is by
  induction on `Xs`, using the previous item and
  `HasLieDerivativeFrechet.lieDerivativeFrechet_eq`. `T.lie` preserves `Vfin T`, so every
  iterated derivative is again a finite vector.
- `mem_smoothVectorsFrechet_harrisMatrixZero T x`: every `x ∈ Vfin T` is a smooth vector
  (`smoothVectorsFrechet`). The derivative conditions are the two previous items, and orbit
  maps are continuous by joint continuity.
- `harishChandraSpace_harrisMatrixZero T`: the Harish-Chandra space of
  `(harrisMatrixZeroRepresentation T).toFrechet` equals `Vfin T`, by
  `mem_harishChandraSpace_iff` and the items above. `harrisZeroHarishChandraEquiv T` is the
  resulting linear equivalence, and `coe_harrisZeroHarishChandraEquiv` and
  `coe_harrisZeroHarishChandraEquiv_symm` (simp) record that it does not change vectors.

## Comparison of the Harish-Chandra pairs

- `coe_mem_harrisUnitaryCompact n k`, `harrisZeroCompactHom n` and
  `continuous_harrisZeroCompactHom n`: the inclusion `R₀.maximalCompact → harrisUnitaryCompact n
  Unit ()`, `k ↦ k`, is a continuous group homomorphism. It is well defined by
  `zeroReductive_maximalCompact` and `harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact`.
- `complexifiedInclusionLinear 𝔩` and `complexifiedInclusion 𝔩`: for a real Lie subalgebra `𝔩`
  of an associative complex algebra `A` (`A` an `ℝ`-algebra through `ℂ`), the complex-linear
  map `ℂ ⊗_ℝ 𝔩 → A`, `a ⊗ X ↦ a X` (`LinearMap.liftBaseChange`). It is a homomorphism of
  complex Lie algebras for the commutator bracket of `A`. On pure tensors,
  `⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆` (`LieAlgebra.ExtendScalars.bracket_tmul`) maps to
  `a b (X Y - Y X) = (a X)(b Y) - (b Y)(a X)`, and both sides are additive in each variable.
  `complexifiedInclusionLinear_tmul` and `complexifiedInclusion_apply` record the formula.
- `harrisZeroLieHom n`: `complexifiedInclusion` for `𝔩 = R₀.lieAlgebra ⊆ 𝕄`, viewed as a Lie
  homomorphism `R₀.complexLieAlgebra → HarrisUnitaryLieAlgebra n Unit`.
  `harrisZeroLieHom_matrices` (simp) gives its matrices. `harrisZeroLieHom_one_tmul` says that
  `1 ⊗ X ↦ mk X`.
- `isTangent_harrisZero n hγ`: a tangent curve `γ` of the pair `R₀.harishChandraPair` with
  tangent vector `X` (`IsPairTangent`) gives a tangent curve `harrisZeroCompactHom n ∘ γ` of
  `harrisUnitaryStabilizerPair n Unit ()` with tangent vector `harrisZeroLieHom n X`. Here
  `X = 1 ⊗ Y`, and the derivative `Y` of `γ` in `𝕄` gives the derivatives of the matrix entries
  by composition with the continuous coordinate functionals. `𝕄` carries the normed structure
  `moduleNormedRing` with its given topology.
- `harrisUnitaryStabilizerPair_ad_harrisZero n k X`: the matrix adjoint action of the image of
  `k` on `harrisZeroLieHom n X` is `harrisZeroLieHom n` of `R₀.harishChandraPair.ad k X`. Both
  sides are complex-linear in `X` (`TensorProduct.AlgebraTensorModule.ext`). On `z ⊗ Y` both are
  `z • (k Y k⁻¹)`.

## The Harish-Chandra module

- `isGKModule_harrisZeroPullback T`: the finite-vector representation of
  `harrisMatrixCompactAction n Unit () T.action` composed with `harrisZeroCompactHom n`, and
  `T.lie` composed with `harrisZeroLieHom n`, satisfy `R₀.IsGKModule`. Each of the four
  conditions follows from `T.isGKModule`:
  - Finiteness: the orbit under the smaller group spans a subspace of the orbit span under the
    matrix compact group.
  - Continuity: compose with the continuous inclusion.
  - Derivatives: apply `T.isGKModule` along the image curve, using `isTangent_harrisZero`.
  - Covariance: use `harrisUnitaryStabilizerPair_ad_harrisZero`.
- `Langlands.Shimura.isGKModule_of_linearEquiv` transfers the module structure along the linear equivalence intertwining the compact actions.
- `harrisZeroCompactRepresentation T` and `harrisZeroLieAction T`: the action of
  `R₀.maximalCompact` and of `R₀.complexLieAlgebra` on the Harish-Chandra space. Both are
  transported from the previous item along `harrisZeroHarishChandraEquiv T`.
  `coe_harrisZeroCompactRepresentation_apply` and `coe_harrisZeroLieAction_apply` give them as
  `T.action` and `T.lie (harrisZeroLieHom n Y)` on underlying vectors.
- `isHarishChandraModuleOf_harrisZero T`: these actions satisfy
  `IsHarishChandraModuleOf R₀ (harrisMatrixZeroRepresentation T).toFrechet`. The compact action
  agrees with `T.action` by definition. On `1 ⊗ X` the Lie action is the derivative
  `lieDerivativeFrechet` by `hasLieDerivativeFrechet_harrisMatrixZero` and
  `harrisZeroLieHom_one_tmul`. The `(𝔤, K)`-module conditions are `isGKModule_harrisZeroPullback`
  transported by the private lemma.
