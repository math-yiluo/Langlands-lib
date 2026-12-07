# Right derivatives along exponential curves in the compact block Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`). The Library defines the right derivative
`rightDerivative (matrixModel F N) X f y` of a smooth function `f : GL_N(F) → ℂ` as the Fréchet
derivative of the extension of `f` to the open set of units of `M_N(F)`, evaluated at `y` in the
direction `yX`. This module proves the familiar curve formula
`R(X) f(y) = d/dt|_{t=0} f(y exp(tX))` and draws from it a locality statement: iterated right
derivatives along directions whose exponential curves stay in a set only see the values of the
function on that set. For a block shape `B` the set of interest is the compact block Levi
`K_M = ∏_i K_{N_i}` (unitary diagonal blocks), with directions the skew-Hermitian matrices of a
single diagonal block. This is what allows the derivatives of the Levi product transforms of
`Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotient`, which
only differentiate along such directions and only evaluate on `K_M`, to be computed from the
restriction of a function to `K_M`.

## Main definitions

- `expCurve F X t`: the curve `t ↦ exp(tX)` in `GL_N(F)`, built from the Library's
  `LinearLieGroup.expUnit`; `coe_expCurve` says its underlying matrix is `NormedSpace.exp (t • X)`
  and `expCurve_zero` that it starts at `1`.
- `compactLevi F B`: the range of `B.leviEmbedding F` on families `k i ∈ unitaryCompact F (B.size i)`
  of unitary blocks.
- `compactLeviDirections B`: the matrices `blockLieEmbedding B l Y` with `Yᴴ = -Y`, that is, a
  skew-Hermitian matrix `Y` placed in the diagonal block `l` (and zero elsewhere).

## Main results

- `hasDerivAt_comp_of_hasDerivAt_val`: if a curve `γ` in `GL_N(F)` has matrix velocity
  `γ(t₀) X` at `t₀`, then `t ↦ f(γ(t))` has derivative `R(X) f(γ(t₀))` at `t₀`. Proof: the chain
  rule for the Fréchet derivative of the units extension of `f` (differentiable by the Library's
  `differentiableAt_unitsExtension`) together with `rightDerivative_eq_fderiv`.
- `hasDerivAt_mul_expCurve`, `hasDerivAt_apply_mul_expCurve`: the curve `u ↦ y exp(uX)` has
  velocity `y exp(tX) X` at `t` (Mathlib's `hasDerivAt_exp_smul_const`), so
  `u ↦ f(y exp(uX))` has derivative `R(X) f(y exp(tX))` at every `t`.
- `rightDerivative_eq_deriv`: the curve formula
  `R(X) f(y) = deriv (fun u => f (y * expCurve F X u)) 0`.
- `iteratedRightDerivative_eqOn`: let `S ⊆ GL_N(F)` and `W ⊆ M_N(F)` be such that
  `y exp(tX) ∈ S` for all `y ∈ S`, `X ∈ W` and real `t`. If two smooth functions agree on `S`,
  then so do their iterated right derivatives `iteratedRightDerivative F Xs` for every word `Xs`
  of letters in `W`. Proof by induction on the word: the derivative of the inner iterated
  derivative along `X` at `y ∈ S` is, by the curve formula, the derivative at `0` of a function of
  `u` whose values only involve points `y exp(uX) ∈ S`, where the inner derivatives agree by
  induction. The smoothness of the inner derivatives is the Library's
  `contMDiff_iteratedRightDerivative`.
- `expCurve_mem_unitaryCompact`: for skew-Hermitian `Y`, `exp(tY)` is unitary (Mathlib's
  `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`, as `tY` is skew-adjoint for real `t`).
- `leviEmbedding_val`: the matrix of `B.leviEmbedding F m` is the block diagonal matrix of the
  blocks `m i`, reindexed along `B.indexEquiv` (true by definition).
- `expCurve_blockLieEmbedding`: `exp(t · blockLieEmbedding B l Y)` is the Levi embedding of the
  family that is `exp(tY)` in block `l` and `1` elsewhere. Proof: reindexing is a continuous
  algebra isomorphism, so it commutes with the exponential (Mathlib's `NormedSpace.map_exp`); the
  exponential of a block diagonal matrix is block diagonal with the exponentials of the blocks
  (`Matrix.exp_blockDiagonal'`); and `exp 0 = 1` in the other blocks.
- `mul_expCurve_mem_compactLevi`: for `y ∈ K_M` and a block direction `X`, `y exp(tX) ∈ K_M`,
  since the Levi embedding is a homomorphism and the blocks stay unitary.
- `iteratedRightDerivative_eqOn_compactLevi`: smooth functions that agree on `K_M` have iterated
  right derivatives along words of block directions that agree on `K_M`.
