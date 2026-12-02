# Products of two closed subgroups of a linear Lie group

`Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition`. Let `𝔸` be a finite-dimensional
complete normed real algebra and let `G`, `P`, `K` be closed subgroups of `𝔸ˣ` with `P ≤ G`,
`K ≤ G` such that every `g ∈ G` is a product `q k` with `q ∈ P`, `k ∈ K`. The module proves
two facts about this situation. On Lie algebras, `𝔤 = 𝔭 ⊔ 𝔨` (`lieSubmodule_eq_sup_of_forall_mul`).
On the groups, the multiplication `P × K → G` has smooth local sections
(`exists_local_mul_sections`). Here `𝔤`, `𝔭`, `𝔨` are the Lie algebras `lieSubmodule G hG`, ... of
the closed subgroups ([ClosedSubgroup](ClosedSubgroup.md)), and smoothness is that of maps between
open subsets of `𝔸`. Namespace `Langlands.LinearLieGroup`.

## Main results

- `IsExpLieAlgebra.exists_exp_mul_exp` (**two-factor exponential coordinates**). Let `H ≤ 𝔸ˣ` carry
  exponential charts for a Lie algebra `𝔥` (`IsExpLieAlgebra H 𝔥`, [Basic](Basic.md)), and let
  `𝔞, 𝔟 ≤ 𝔥` with `𝔥 ≤ 𝔞 ⊔ 𝔟` and `𝔞 ⊓ 𝔟 = 0`. Then there are an open set `O ∋ 1` of `𝔸` and maps
  `α, β : 𝔸 → 𝔸`, smooth on `O`, with `α x ∈ 𝔞` and `β x ∈ 𝔟` for all `x`, such that
  `exp (α y) · exp (β y) = y` for every `y ∈ H` lying in `O`.
- `lieSubmodule_eq_sup_of_forall_mul` proves
  `lieSubmodule G hG = lieSubmodule P hP ⊔ lieSubmodule K hK` under these hypotheses.
- `exists_local_mul_sections` proves that for any `g₀ ∈ G`, there are an open
  set `U ∋ g₀` of `𝔸` and maps `σ, τ : 𝔸 → 𝔸`, smooth on `U`, such that every `g ∈ G` lying in `U`
  is `q k` with `q ∈ P`, `k ∈ K`, `q = σ g` and `k = τ g` in `𝔸`.

## Auxiliary results

- `expMulExpLog 𝔞 𝔟 𝔠 (a, b, c) = log (exp a · exp b) + c` on `𝔞 × 𝔟 × 𝔠`, with the local logarithm
  `(expPartialHomeomorph 𝔸).symm` of [Exponential](Exponential.md). It is smooth where
  `exp a · exp b` lies in the domain of the logarithm (`contDiffOn_expMulExpLog`), and its derivative
  at `0` is `sumMap 𝔞 𝔟 𝔠 : (a, b, c) ↦ a + b + c` (`hasFDerivAt_expMulExpLog_zero`).
- `bijective_sumMap` gives a linear bijection `sumMap 𝔞 𝔟 𝔠 : 𝔞 × 𝔟 × 𝔠 → 𝔸`
  when `𝔞, 𝔟 ≤ 𝔥 ≤ 𝔞 ⊔ 𝔟`, `𝔞 ⊓ 𝔟 = 0` and `𝔠` is a complement of `𝔥`.
- `exists_inf_complement 𝔭 𝔨` gives a subspace `𝔭' ≤ 𝔭` with `𝔭 ≤ 𝔭' ⊔ (𝔭 ⊓ 𝔨)` and
  `𝔭' ⊓ (𝔭 ⊓ 𝔨) = 𝔭' ⊓ 𝔨 = 0`.
- `lieSubmodule_mono` shows that `P ≤ G` implies `lieSubmodule P hP ≤ lieSubmodule G hG`.
- `finrank_le_dimH_image` shows that the Hausdorff dimension of `G`, seen as a subset of `𝔸`, is at least
  `dim (lieSubmodule G hG)`.

## Proofs

**Two-factor exponential coordinates.** Choose a complement `𝔠` of `𝔥` in `𝔸` and read
`expMulExpLog 𝔞 𝔟 𝔠` through the linear isomorphism `sumMap 𝔞 𝔟 𝔠` (`bijective_sumMap`). The result
`Ψ : 𝔸 → 𝔸` is smooth near `0`, `Ψ 0 = 0`, and its derivative at `0` is the identity. Mathlib's
inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`) gives a local inverse. Restricting
it to where the derivative of `Ψ` stays invertible and `exp a · exp b` stays in the neighbourhood
`nhdOne` of the exponential charts of `H` makes the inverse smooth (`OpenPartialHomeomorph.contDiffAt_symm`).
For `y ∈ H` near `1`, let `(a, b, c)` be the preimage of `log y`. Then `exp a · exp b ∈ H` is near
`1`, so its logarithm lies in `𝔥`, and so does `log y`. Hence `c = log y - log (exp a · exp b)` lies
in `𝔥 ∩ 𝔠 = 0`, so `log (exp a · exp b) = log y` and `exp a · exp b = y`. Set `α y = a`, `β y = b`.

**Lie algebra of a product.** `lieSubmodule_mono` gives `𝔭 ⊔ 𝔨 ≤ 𝔤`. Equality follows from
`dim 𝔤 ≤ dim (𝔭 ⊔ 𝔨)`, which the proof gets from Hausdorff dimension.
Choose `𝔭'` by `exists_inf_complement`. By the two-factor coordinates for `P` (with
`𝔞 = 𝔭'`, `𝔟 = 𝔭 ⊓ 𝔨`), every element of `P` near a point `q₀ ∈ P` is `q₀ exp A exp B` with
`A ∈ 𝔭'`, `B ∈ 𝔭 ⊓ 𝔨`. By the exponential charts of `K`, every element of `K` near `k₀ ∈ K` is
`exp C k₀` with `C ∈ 𝔨`. The groups `P` and `K` are second countable
(`secondCountableTopology_subgroup`), so countably many such neighbourhoods cover them
(`TopologicalSpace.countable_cover_nhds`). For `g = q k ∈ G` with `q = q₀ exp A exp B` and
`exp B · k = exp C k₀`, one gets `g = q₀ exp A exp C k₀`. So `G` lies in a countable union of
ranges of the differentiable maps `(A, C) ↦ q₀ exp A exp C k₀` on `𝔭' × 𝔨`, and its Hausdorff
dimension is at most `dim 𝔭' + dim 𝔨` (`dimH_iUnion`, `Differentiable.dimH_range_le`). Since
`𝔭' ⊓ 𝔨 = 0`, this is `dim (𝔭' ⊔ 𝔨) ≤ dim (𝔭 ⊔ 𝔨)`. For the lower bound,
`finrank_le_dimH_image` uses the image under `exp` of an open neighbourhood of `0` in `𝔤`. This
image lies in `G`, and the differentiable local logarithm maps it back onto the neighbourhood,
which has Hausdorff dimension `dim 𝔤` (`Real.dimH_of_mem_nhds`).

**Local sections.** Write `g₀ = q₀ k₀` with `q₀ ∈ P`, `k₀ ∈ K`, and choose `𝔭'` by
`exists_inf_complement`. Then `𝔭', 𝔨 ≤ 𝔤`, `𝔭' ⊓ 𝔨 = 0` and, by the previous result,
`𝔤 = 𝔭 ⊔ 𝔨 ≤ 𝔭' ⊔ 𝔨`. The two-factor coordinates for `G` (with `𝔞 = 𝔭'`, `𝔟 = 𝔨`) give `O`, `α`
and `β`. Let `L x = q₀⁻¹ x k₀⁻¹`, `U = L⁻¹(O)`, `σ x = q₀ exp (α (L x))` and
`τ x = exp (β (L x)) k₀`. For `g ∈ G ∩ U`, `y = q₀⁻¹ g k₀⁻¹ ∈ G` is `exp (α y) exp (β y)`. So
`g = σ g · τ g`, with `σ g ∈ P` because `α y ∈ 𝔭' ≤ 𝔭`, and `τ g ∈ K` because `β y ∈ 𝔨`.

## Origin

The Lie group submersion criterion for multiplication comes from the differential at `(q, k)`,
whose image in the ambient algebra is `q (𝔭 + 𝔨) k`. The module derives the required Lie algebra
equality from surjectivity using Mathlib's Hausdorff-dimension bound on the ranges of the
countably many exponential maps above. The local sections use the inverse function theorem in
the ambient algebra.
