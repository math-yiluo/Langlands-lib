# The pair `(𝔤_ℂ, K)` of a linear real reductive group

Module `Langlands.Representation.RealReductive.Pair`, namespace `Langlands.RealReductive`.
For a linear real reductive group `R : RealReductiveGroup 𝔸 G` (module
`Langlands.Representation.RealReductive.Basic`), with real Lie algebra `R.lieAlgebra`,
complexified Lie algebra `R.complexLieAlgebra = ℂ ⊗_ℝ R.lieAlgebra` and complex subalgebra
`R.kAlgebra` (module `Langlands.Representation.RealReductive.LieAlgebra`), the module defines

`R.harishChandraPair : HarishChandraPair R.maximalCompact R.complexLieAlgebra`,

the pair data of `R` in the sense of the structure
`Langlands.Archimedean.HarishChandraPair` (module
`Langlands.Representation.Archimedean.HarishChandraPair`), together with the adjoint action
of `K = R.maximalCompact` on the real and the complexified Lie algebra and the tangent
relation of curves in `K`.

## Source

Knapp–Vogan, *Cohomological Induction and Unitary Representations* (1995), (1.64), printed
p. 67: a pair `(𝔤, K)` consists of a finite-dimensional complex Lie algebra `𝔤` and a compact
Lie group `K` with the properties "(i) the complexified Lie algebra `𝔨` of `K` is a
subalgebra of `𝔤`; (ii) `K` acts on `𝔤` by automorphisms `Ad(k)` extending the adjoint
action on `𝔨`; (iii) the differential of `Ad(K)` is `ad(𝔨) ⊆ ad(𝔤)`" (the source's wording,
with its symbols written in Unicode). The pair of this module is of the kind of
Knapp–Vogan's (1.65), same page: "There is a real Lie group `G` with complexified Lie algebra
`𝔤` such that `K` is a compact subgroup of `G` for which `𝔨` and `Ad` are compatible with the
definitions imposed by `G`." Here `𝔤 = 𝔤_ℂ` is the complexification of the real Lie algebra
`𝔤₀ = R.lieAlgebra` of `G`, and `Ad(k)` is the complex-linear extension of the adjoint action
of `K` on `𝔤₀`.

Wallach, *Real Reductive Groups I* (1988), §2.1.4, printed p. 43: with `θ(X) = -X*` on `𝔤`,
`𝔨` is "the `+1` eigenspace for `θ` in `𝔤`", and "(1) `𝔨` is the Lie algebra of a compact
subgroup of `G`". The Library's `R.realKAlgebra` is this `+1`-eigenspace
(`mem_realKAlgebra_iff_lieCartan`), `R.kAlgebra` is its complex span inside `𝔤_ℂ`, and
`R.maximalCompact` is the subgroup of the `g ∈ G` with `g† g = 1`
(`mem_maximalCompact_iff_dagger_mul_self`).

## The adjoint action of `K` on the real Lie algebra

- `maximalCompactAdjoint : R.maximalCompact →* (R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra)`: `k`
  acts by `IsExpLieAlgebra.adjoint` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar`) of the image of `G` in `𝔸ˣ`,
  for its exponential Lie algebra `R.isExpLieAlgebra`, at the element `toUnits k`. The
  normed-algebra structure needed by `IsExpLieAlgebra` is `moduleNormedRing 𝔸` /
  `moduleNormedAlgebra 𝔸`, whose topology is the given topology of `𝔸`.
- `coe_maximalCompactAdjoint` (by `rfl`): the value in `𝔸` is
  `toUnits k * X * (toUnits k)⁻¹`, conjugation in `𝔸`.
- `maximalCompactAdjoint_lie`: `Ad(k)` preserves the commutator bracket,
  `k (X Y - Y X) k⁻¹ = (k X k⁻¹)(k Y k⁻¹) - (k Y k⁻¹)(k X k⁻¹)`, by inserting
  `k⁻¹ k = 1` and a non-commutative ring computation.
- `maximalCompactAdjoint_mem_realKAlgebra`: `Ad(k)` preserves `R.realKAlgebra`, the elements
  with `X† = -X`. For `k ∈ R.maximalCompact` one has `k† k = 1`
  (`mem_maximalCompact_iff_dagger_mul_self`), hence `k† = k⁻¹` and `(k⁻¹)† = k`, and
  `(k X k⁻¹)† = (k⁻¹)† X† k† = k X† k⁻¹ = -(k X k⁻¹)`.
- `maximalCompactLieAdjoint k : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra`: `Ad(k)` as a homomorphism of
  real Lie algebras.

## The adjoint action of `K` on `𝔤_ℂ`

- `pairAdjoint : Representation ℂ R.maximalCompact R.complexLieAlgebra`: `k` acts by the
  base change `(R.maximalCompactAdjoint k).baseChange ℂ`, that is, `1 ⊗ Ad(k)`; it is a group
  homomorphism by `LinearMap.baseChange_one` and `LinearMap.baseChange_mul`.
  `pairAdjoint_tmul` (by `rfl`): `Ad(k) (z ⊗ X) = z ⊗ Ad(k) X`.
- `pairAdjoint_apply_eq_extendScalars`: `R.pairAdjoint k` agrees with Mathlib's extension of
  scalars `LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ)` of `R.maximalCompactLieAdjoint k`
  (induction on tensors).
- `pairAdjoint_lie`: `Ad(k) ⁅x, y⁆ = ⁅Ad(k) x, Ad(k) y⁆` on `𝔤_ℂ`, because the extension of
  scalars of a Lie algebra homomorphism is a Lie algebra homomorphism (`LieHom.map_lie`).
- `pairAdjoint_mem_kAlgebra`: `Ad(k)` preserves `R.kAlgebra`. By
  `kAlgebra_toSubmodule_eq_span`, `R.kAlgebra` is the complex span of the elements `1 ⊗ X`
  with `X ∈ R.realKAlgebra`; each is sent to `1 ⊗ Ad(k) X`, which lies in
  `R.kAlgebra` by `maximalCompactAdjoint_mem_realKAlgebra`.

## The tangent relation

`IsPairTangent γ x`, for a curve `γ : ℝ → R.maximalCompact` and `x ∈ R.complexLieAlgebra`,
holds when `γ 0 = 1` and `x = 1 ⊗ Y` for some `Y ∈ R.lieAlgebra` such that the curve
`t ↦ toUnits (γ t)` in `𝔸` has derivative `Y` at `0`.

**Formulation used.** Differentiability is taken for the curve `t ↦ toUnits (γ t)` in `𝔸`,
not in the exponential chart of `G` at `1`. The derivative is Mathlib's `HasDerivAt` for
the given topology of `𝔸`, which is the module topology (`IsModuleTopology ℝ 𝔸`); `HasDerivAt`
needs only a topological vector space. Since `𝔸` is finite-dimensional, this is the
ordinary Fréchet derivative for any norm on `𝔸`, for instance the norm of
`moduleNormedRing 𝔸`.

The two formulations agree; the module does not prove this. The chart of
`expChartedSpace` at `1` is a local inverse of `R.exp` (`expChart_symm_apply`), and
`toUnits (R.exp X) = exp X` in `𝔸` (`coe_toUnits_exp`). If the chart curve `c(t)` is
differentiable at `0` with derivative `Y`, then `toUnits (γ t) = exp (c t)` near `0` has
derivative `Y`, since `exp` has differential the identity at `0`. Conversely, if
`t ↦ toUnits (γ t)` has derivative `Y` at `0`, it is continuous at `0`; as `toUnits` is an
embedding and `𝔸ˣ` carries the subspace topology of `𝔸` in finite dimension, `γ t` tends to
`1` in `G`. For small `t`, `c t` is then defined and small, and `c t = log (toUnits (γ t))`
for the analytic local inverse `log` of `exp` near `1` in `𝔸`, whose differential at `1` is
the identity; hence `c` has derivative `Y` at `0`.

The tangent vectors of the one-parameter subgroups of `K`:

- `exp_mem_maximalCompact`: for `Y ∈ R.realKAlgebra`, `R.exp Y ∈ R.maximalCompact`, since
  `(exp Y)† = exp (Y†) = exp (-Y) = (exp Y)⁻¹` (`involution_apply_exp`, `toUnits_exp`).
- `maximalCompactOneParameter hY : ℝ → R.maximalCompact`, `t ↦ R.exp (t • Y)`.
- `isPairTangent_maximalCompactOneParameter`: it is a tangent curve with tangent vector
  `1 ⊗ Y`; the derivative comes from Mathlib's `hasDerivAt_exp_smul_const`. So every
  element `1 ⊗ Y` with `Y ∈ R.realKAlgebra` is a tangent vector, and these elements span
  `R.kAlgebra` over `ℂ` (`kAlgebra_toSubmodule_eq_span`).

## The pair

`harishChandraPair` has the fields

- `kAlgebra := R.kAlgebra`;
- `realForm := Set.range fun X : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X`, the image `1 ⊗ 𝔤₀` of
  the real Lie algebra;
- `ad := R.pairAdjoint`, with `ad_lie := R.pairAdjoint_lie` and `ad_mem_kAlgebra` from
  `pairAdjoint_mem_kAlgebra`;
- `IsTangent := R.IsPairTangent`.

The lemmas `harishChandraPair_kAlgebra`, `harishChandraPair_realForm`, `harishChandraPair_ad`
and `harishChandraPair_isTangent` (all `rfl`, tagged `simp`) unfold the fields.

## What the module does not prove

- The compatibility conditions `HarishChandraPair.IsCompatible` for
  `R.harishChandraPair`: among them that every tangent vector lies in `R.kAlgebra` and in
  the real form, that `realForm` is a real form of `𝔤_ℂ`, and the conjugation and
  differential properties of `IsTangent`. The module proves only that every element
  `1 ⊗ Y`, `Y ∈ R.realKAlgebra`, is a tangent vector
  (`isPairTangent_maximalCompactOneParameter`).
- That `R.maximalCompact` is compact, or that `R.realKAlgebra` is its Lie algebra.
