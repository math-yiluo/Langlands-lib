# The action of `(Z_G(A) ∩ K)` and `𝔞` on the nilradical quotient

Let `P` be a parabolic pair with split component `𝔞`, restricted root spaces
`𝔤_α = {Y ∈ 𝔤 | H Y - Y H = α(H) Y for H ∈ 𝔞}` (`ParabolicPair.rootSpace`) and nilradical
`𝔫 = ⨆_{α > 0} 𝔤_α` (`ParabolicPair.nilradical`), and let `𝔫_ℂ` be its complexification
(`ParabolicPair.complexNilradical`). For a `(𝔤_ℂ, K)`-module `X`, `X.nilradicalPower P 1` is
the subspace `𝔫_ℂ X`. This module shows that `𝔫_ℂ X` is stable under the elements of `K` that
centralize `𝔞` and under `1 ⊗ H` for `H ∈ 𝔞`, and that these operators commute with one
another. So they act on `X ⧸ 𝔫_ℂ X`, the space `H₀(𝔫, X)` of `𝔫`-coinvariants. This is the
structure on `H₀(𝔫, X)` used in Wallach, *Real Reductive Groups I* (1988), §3.8, printed
pp. 97–100, where `M` and `A` act on `X/𝔫X`.

## Results on root spaces and the nilradical

- `Submodule.baseChange_apply_mem`: a real-linear map sending `p` into `q` sends `ℂ ⊗ p` into
  `ℂ ⊗ q`.
- `ParabolicPair.mem_rootSpace_iff`: `Y ∈ 𝔤_α` iff `Y ∈ 𝔤` and `H Y - Y H = α(H) Y` for every
  `H ∈ 𝔞`.
- `ParabolicPair.apply_mem_nilradical_of_rootSpace`: a linear map sending every positive root
  space into `𝔫` sends `𝔫` into itself.
- `ParabolicPair.ad_mem_rootSpace` and `ParabolicPair.ad_mem_nilradical_of_mem_compactLevi`: for `k ∈ K` with
  `k ∈ Z_G(A)` (`P.leviSubgroup`), `Ad(k)` preserves each `𝔤_α` and hence `𝔫`. Since
  `k H k⁻¹ = H`, `k` commutes with each `H ∈ 𝔞`, and
  `H (k Y k⁻¹) - (k Y k⁻¹) H = k (H Y - Y H) k⁻¹ = α(H) k Y k⁻¹`. Membership of `k Y k⁻¹` in `𝔤`
  is the adjoint action of `K` on `𝔤` (`RealReductiveGroup.maximalCompactAdjoint`).
- `ParabolicPair.mul_sub_mul_mem_nilradical_of_mem_splitPart`: `[H, 𝔫] ⊆ 𝔫` for `H ∈ 𝔞`, since
  `[H, Y] = α(H) Y` on `𝔤_α`.
- `ParabolicPair.pairAdjoint_mem_complexNilradical`: for such `k`, the complexified adjoint
  action `RealReductiveGroup.pairAdjoint k = Ad(k) ⊗ 1` preserves `𝔫_ℂ`, by
  `Submodule.baseChange_apply_mem`.
- `ParabolicPair.pairAdjoint_one_tmul_splitPart`: for such `k`, `Ad(k)` fixes `1 ⊗ H` for
  `H ∈ 𝔞`.
- `ParabolicPair.lie_one_tmul_splitPart_mem_complexNilradical`: `⁅1 ⊗ H, 𝔫_ℂ⁆ ⊆ 𝔫_ℂ`, checked
  on pure tensors with `⁅1 ⊗ H, c ⊗ Y⁆ = c ⊗ [H, Y]`.
- `ParabolicPair.lie_one_tmul_splitPart`: `⁅1 ⊗ H, 1 ⊗ H'⁆ = 0`, since `𝔞` is commutative
  (`ParabolicPair.commute`).

## Results on `𝔫_ℂ X`

- `GKModule.lieAction_mem_nilradicalPower_one`: `Y x ∈ 𝔫_ℂ X` for `Y ∈ 𝔫_ℂ` and every `x`.
- `GKModule.compactAction_mem_nilradicalPower_one`: `𝔫_ℂ X` is stable under each `k ∈ K` that
  centralizes `𝔞`. On a spanning vector, `k (Y z) = (Ad(k) Y)(k z)` with `Ad(k) Y ∈ 𝔫_ℂ`.
- `GKModule.lieAction_splitPart_mem_nilradicalPower_one`: `𝔫_ℂ X` is stable under `1 ⊗ H` for
  `H ∈ 𝔞`, since `H (Y z) = Y (H z) + ⁅H, Y⁆ z` with `⁅H, Y⁆ ∈ 𝔫_ℂ`.
- `GKModule.compactAction_lieAction_splitPart`: such `k` commute with the action of `1 ⊗ H`, by
  `k (Z x) = (Ad(k) Z)(k x)` and `Ad(k)(1 ⊗ H) = 1 ⊗ H`.
- `GKModule.lieAction_splitPart_comm`: the actions of `1 ⊗ H` and `1 ⊗ H'` commute, because the
  Lie action maps the bracket `⁅1 ⊗ H, 1 ⊗ H'⁆ = 0` to the commutator of the two operators.
