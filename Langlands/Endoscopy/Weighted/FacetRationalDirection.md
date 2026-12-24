# Integral pairings with the root signs of a point of the fixed apartment

Module `Langlands.Endoscopy.Weighted.FacetRationalDirection`.

The fixed apartment `t.flat e ∅` of a transport `t : Transport R k` consists of the real
cocharacters `D.XQ →ₗ[ℚ] ℝ` (through `e`) that are invariant under the automorphisms
`t.weight τ` of the characters. The cocharacters over `F` of a chart give *integral* points of
this space: integral pairings `w : D.X →ₗ[ℤ] ℤ`, seen as real cocharacters by
`realDirection w`. This module shows that every point of the fixed apartment can be replaced by
such an integral point with the same sign on every root. This is the usual step of passing from
a real point of a chamber or face of the root hyperplanes to a rational one-parameter subgroup
with the same signs on the roots, hence (by the sign criterion of
`Langlands.Endoscopy.Weighted.FacetApartmentSigns`) with the same parabolic and centralizer.

## Statements

- `exists_integral_signs (μ : X →ₗ[ℤ] ℝ) (s : Finset X)`: for a finitely generated abelian
  group `X`, there is `w : X →ₗ[ℤ] ℤ` such that
  - `w ∘ₗ f = w` for every endomorphism `f` of `X` with `μ ∘ₗ f = μ`, and
  - for every `χ ∈ s`, `0 < w χ ↔ 0 < μ χ` and `w χ = 0 ↔ μ χ = 0`.
- `symm_realDirection_mem_flat_of_invariant t e (hw : ∀ τ χ, w (t.weight τ χ) = w χ)`: the
  real cocharacter of an integral pairing invariant under the transport lies in the fixed
  apartment, `e.symm (realDirection w) ∈ t.flat e ∅`.
- `Transport.exists_integral_direction t e μ` for `μ : t.flat e ∅`: there is
  `w : D.X →ₗ[ℤ] ℤ` with `∀ τ χ, w (t.weight τ χ) = w χ` such that for every index `a : D.I`
  the value `w (D.datum.root a)` has the sign of `⟪t.rootVector e a, μ⟫`, and is zero exactly
  when this inner product is zero.
- `Transport.integralDirection t e μ : D.X →ₗ[ℤ] ℤ` (definition): the pairing chosen from
  `exists_integral_direction`. Its properties are `integralDirection_weight` (invariance under
  the transport), `integralDirection_root_pos_iff`, `integralDirection_root_eq_zero_iff` (the
  root signs of `μ`) and `symm_realDirection_integralDirection_mem_flat` (its real cocharacter
  lies in `t.flat e ∅`, by `symm_realDirection_mem_flat_of_invariant`).
- `Transport.exists_flatDirection t e μ`: the same pairing together with the membership proof
  `hw` of its real cocharacter in the fixed apartment, stated with the point
  `t.flatDirection e hw` of `Langlands.Endoscopy.Weighted.FacetChamberSigns`: its inner products
  with all root vectors have the signs of those of `μ`.

## Proof of `exists_integral_signs`

Let `M ⊆ ℝ` be the image of `μ`, a finitely generated subgroup of `ℝ`. It is torsion-free,
hence free (`Module.free_of_finite_type_torsion_free'`); let `β` be a basis
(`Module.finBasis ℤ M`), indexed by `Fin m`, and write `r_k = β k ∈ ℝ`. The coordinate maps
`λ_k = β.coord k ∘ₗ μ.rangeRestrict : X →ₗ[ℤ] ℤ` satisfy

  `μ χ = ∑_k λ_k(χ) · r_k`  (from `Basis.sum_repr`).

Three facts follow at once:

1. If `μ ∘ₗ f = μ`, then `μ.rangeRestrict ∘ₗ f = μ.rangeRestrict` and so `λ_k ∘ₗ f = λ_k`.
2. If `μ χ = 0`, then `μ.rangeRestrict χ = 0` and so all `λ_k(χ) = 0`: because the `r_k` are
   linearly independent over `ℤ`, the zeros of `μ` are zeros of every `λ_k`.
3. For `y ∈ ℝ^m` put `g_χ(y) = ∑_k λ_k(χ) · y_k`; then `g_χ(r) = μ χ`.

The set `O` of `y ∈ ℝ^m` with `0 < g_χ(y) · μ χ` for every `χ ∈ s` with `μ χ ≠ 0` is open (a
finite intersection, `isOpen_biInter_finset`, of preimages of `(0, ∞)` under continuous maps)
and contains `r` (there the product is `(μ χ)^2`). The rational points are dense in `ℝ^m`
(`DenseRange.piMap` and `Rat.denseRange_cast`), so some `q ∈ ℚ^m` lies in `O`. Let `N` be the
product of the denominators of the `q_k`; then `N · q_k` is an integer `p_k` (from
`Rat.den_mul_eq_num`), and `w = ∑_k p_k • λ_k` has `w χ = N · g_χ(q)`. By (1), `w ∘ₗ f = w`
whenever `μ ∘ₗ f = μ`. For `χ ∈ s` with `μ χ ≠ 0`, `0 < w χ · μ χ`, so `w χ` and `μ χ` have the
same strict sign (`pos_iff_pos_of_mul_pos`) and `w χ ≠ 0`; for `μ χ = 0`, `w χ = 0` by (2).

## Proof of `Transport.exists_integral_direction`

Apply `exists_integral_signs` to `μ₀ = (e μ).restrictScalars ℤ ∘ₗ ratMap D.X`, the restriction
of the real cocharacter of `μ` to the characters, and to the finite set of roots
`{D.datum.root a | a : D.I}` (the index type `D.I` is finite). Invariance of `μ` under the
transport says `e μ ((t.weight τ).baseChange ℤ ℚ _ _ z) = e μ z`; at `z = ratMap D.X χ` this is
`μ₀ (t.weight τ χ) = μ₀ χ`, since the base change of `t.weight τ` sends `1 ⊗ χ` to
`1 ⊗ t.weight τ χ`. So `μ₀ ∘ₗ t.weight τ = μ₀` and the integral pairing is invariant. The
inner product `⟪t.rootVector e a, μ⟫` is `μ₀ (D.datum.root a)` by `Transport.inner_rootVector`,
which gives the signs.

`symm_realDirection_mem_flat_of_invariant` checks the two conditions of `t.flat e ∅`: the
geometric condition is empty for the empty set of roots, and invariance is
`realDirection_baseChange` of `Langlands.Endoscopy.Weighted.FacetChartDirection`.
`Transport.exists_flatDirection` rewrites the signs with `Transport.inner_flatDirection`.
