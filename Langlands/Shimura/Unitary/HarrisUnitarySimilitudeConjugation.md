# Conjugation of the Harris unitary group by a similitude

Let `σ = harrisArchimedeanInvolution n I d` be the involution of `∏_I M_n(ℂ)` that is the
adjoint for the hermitian form of signature `(n-1,1)` at the place `d` and of signature
`(n,0)` at the other places. A similitude of `σ` is a pair `(s, c)` with `s σ(s) = c`, and
the unitary group `U = HarrisUnitaryGroup n I d` is the group of units `u` with
`u σ(u) = 1`. Conjugation by any similitude gives a continuous automorphism of `U` by
normality of the multiplier kernel. When every matrix coordinate of `s` is unitary,
conjugation also preserves the fixed compact subgroup. Its compact restriction and
differential then give compatible maps for twisting modules of the Harris Harish-Chandra
pair. In rank two with a single place, the coordinate exchange has multiplier `-1` and
satisfies this unitarity condition.

## An abstract twisting lemma

`HarishChandraPair.IsGKModule.comp_automorphism`: let `(ρ, ξ)` be a `(𝔤, K)`-module for a
Harish-Chandra pair `P`. Let `α : K →* K` be a continuous homomorphism and
`β : 𝔤 →ₗ⁅ℂ⁆ 𝔤` a Lie algebra homomorphism such that
`β (Ad(k) X) = Ad(α k) (β X)` and `β` carries a tangent vector of a curve `γ` to a tangent
vector of `α ∘ γ`. Then `(ρ ∘ α, ξ ∘ β)` is a `(𝔤, K)`-module. Each axiom is checked
directly: the `K`-orbit of a vector under `ρ ∘ α` spans a subspace of its `K`-orbit span
under `ρ`, continuity and differentiability of matrix coefficients come from those of
`(ρ, ξ)` along `α`, and the covariance identity uses the compatibility of `β` with `Ad`.

## Conjugation by a similitude

Fix a similitude `s` of `σ`.

- `similitude_conj_mem_unitary` and `similitude_inv_conj_mem_unitary`: `s u s⁻¹` and
  `s⁻¹ u s` lie in `U` when `u` does. The proof transports `u` to the kernel of the
  multiplier by `unitaryEquivKernel` and uses that a kernel is a normal subgroup.
- `harrisUnitaryConj s : U ≃ₜ* U` is the conjugation `u ↦ s u s⁻¹`, a homeomorphic group
  automorphism, with `coe_harrisUnitaryConj`.
- `harrisUnitaryLieConj s` is the conjugation `X ↦ s X s⁻¹` of the Lie algebra
  `∏_I 𝔤𝔩_n(ℂ)`, that is `ComplexGenericLarge.conjLieB` at `s`;
  `matrices_harrisUnitaryLieConj` gives it coordinatewise.
- `isHarrisUnitaryTangent_harrisUnitaryConj`: if `γ` is a curve in `U` through `1` with
  tangent vector `Y` (entrywise derivatives at `0`), then `t ↦ s γ(t) s⁻¹` has tangent
  vector `s Y s⁻¹`. This is the derivative of a product with two constant factors.
- `harrisUnitaryLieConj_adjoint`: `s (g X g⁻¹) s⁻¹ = (s g s⁻¹)(s X s⁻¹)(s g s⁻¹)⁻¹`, so the
  differential of the conjugation intertwines the adjoint actions.

The compact subgroup `K_c = harrisUnitaryCompact n I d` consists of the elements of `U`
whose coordinates are unitary matrices. Suppose that every coordinate of `s` is unitary:
`s_i s_i* = 1` for all `i`. Then:

- `harrisUnitaryConj_mem_compact`: conjugation by `s` preserves `K_c`, because then
  `s_i⁻¹ = s_i*` and `s_i k_i s_i*` is unitary for unitary `k_i`.
- `harrisUnitaryCompactConj s hs : K_c →* K_c` is the restricted conjugation, continuous
  by `continuous_harrisUnitaryCompactConj`.
- `isGKModule_comp_harrisUnitaryConj`: twisting a Harish-Chandra module of the
  stabilizer pair `harrisUnitaryStabilizerPair n I d` (the pair `(𝔤¹, K_c)`) by these
  conjugations gives a Harish-Chandra module. It is the abstract twisting lemma applied
  to `harrisUnitaryCompactConj s hs` and `harrisUnitaryLieConj s`.

## The exchange similitude in rank two

- `harrisExchangeMatrix` is `w = !![0, 1; 1, 0]`. The lemmas `harrisExchangeMatrix_mul_self`
  (`w w = 1`) and `harrisExchangeMatrix_mul_star` (`w w* = 1`) hold, and
  `harrisExchangeMatrix_similitude` states `w · signatureAdjoint 2 1 w = -1`, that is,
  `w` is a similitude of multiplier `-1` for the form of signature `(1,1)`. All three are
  entrywise computations.
- `harrisExchangeUnit J` is `w` at every coordinate, as a unit of `∏_J M_2(ℂ)` (its
  own inverse).
- `harrisExchangeSimilitude hplace`: when `d` is the only element of `I` (hypothesis
  `hplace : ∀ i, i = d`), the involution `harrisArchimedeanInvolution 2 I d` has signature
  `(1,1)` at every coordinate, and `(harrisExchangeUnit I, -1)` is a similitude.
  `harrisExchangeSimilitude_apply` gives its coordinates and
  `harrisExchangeSimilitude_mul_star` shows that they are unitary, so the results above
  for the compact subgroup apply.
- `harrisUnitaryConj_harrisExchangeSimilitude_involutive`: conjugation by the exchange
  similitude is an involution of `U`, since `w² = 1`.

