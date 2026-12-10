# Derivations and eigenbases for a Lie algebra with a positive adjoint form

Module `Langlands.Representation.RealReductive.PositiveAdjointFormDerivation`, namespace
`Langlands.Algebra.IsPositiveAdjointForm`.

Setting: `𝔤` is a finite-dimensional real Lie algebra with a positive adjoint form,
`h : Langlands.Algebra.IsPositiveAdjointForm B θ` (module `LieAlgebraCentralRadical`): `B` is
symmetric and positive definite, `θ` is involutive, and `B ⁅x, y⁆ z = B y ⁅θ x, z⁆`. So the
`B`-adjoint of `ad x` is `ad (θ x)`, and `ad X` is `B`-symmetric when `θ X = X`.

## Statements

- `exists_orthonormal_basis`: `𝔤` has a `B`-orthonormal basis (Mathlib's
  `LinearMap.BilinForm.exists_orthogonal_basis`, rescaled by `B (vᵢ, vᵢ)^{-1/2}`).
  `repr_eq_of_orthonormal`: in such a basis the coordinates are `B x uᵢ`;
  `trace_eq_sum_of_orthonormal`: `trace F = ∑ B (F uᵢ) uᵢ`.
- `eq_zero_of_trace_mul_eq_zero`: if `B (T a) c = B a (S c)` for all `a`, `c` and
  `trace (T S) = 0`, then `T = 0`. In an orthonormal basis `trace (T S) = ∑ B (S uᵢ) (S uᵢ)`, so
  `S = 0`, and then `B (T a) (T a) = B a (S (T a)) = 0`.
- `killing 𝔤`: the Killing form `κ (x, y) = trace (ad x ∘ ad y)` (`killing_apply`).
- `mem_center_of_killing`: if `κ (x, z) = 0` for all `z`, then `x` is central; apply the previous
  item to `T = ad x`, `S = ad (θ x)` and `trace (ad x ∘ ad (θ x)) = κ (x, θ x) = 0`.
- `lie_eq_zero_of_mem_center`: a central bracket `⁅y, X⁆` is `0`, since
  `B ⁅y, X⁆ ⁅y, X⁆ = B X ⁅θ y, ⁅y, X⁆⁆ = 0`.
- `exists_eq_ad_of_derivation` (**derivations vanishing on the centre are inner**): for a
  derivation `D` of `𝔤` with `D z = 0` for every central `z`, there is `y` with `D x = ⁅y, x⁆`.
- `exists_eigenbasis`: for `X` with `θ X = X`, there are a basis `v` of `𝔤` and real numbers `μ`
  with `⁅X, vᵢ⁆ = μᵢ • vᵢ`.

## Proofs

`exists_eq_ad_of_derivation` is the reductive form of the theorem that every derivation of a
semisimple Lie algebra is inner (Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Springer, 1972, §5.3, Theorem, printed p. 23), and its proof uses the Killing
form in the same way, with positivity replacing Cartan's criterion. Let `𝔰` be the
`B`-orthogonal complement of the centre `𝔷`, so `𝔤 = 𝔷 ⊕ 𝔰`. The map
`𝔰 → Dual 𝔰`, `y ↦ κ (y, ·)` is injective: if `κ (y, ·)` vanishes on `𝔰`, it vanishes on `𝔤`
(`ad z = 0` for central `z`), so `y` is central by `mem_center_of_killing`, and `y ∈ 𝔷 ∩ 𝔰 = 0`.
By dimension it is surjective, and gives `y ∈ 𝔰` with `κ (y, x) = trace (D ∘ ad x)` for `x ∈ 𝔰`,
hence for all `x`. For the derivation `D' = D - ad y`, `trace (D' ∘ ad x) = 0` for all `x`, and
`ad (D' x) = D' ∘ ad x - ad x ∘ D'`. Cyclicity of the trace gives
`κ (D' x, z) = trace (D' ∘ ad ⁅x, z⁆) = 0`, so `D' x` is central for every `x`. Then
`D' ⁅a, b⁆ = ⁅D' a, b⁆ + ⁅a, D' b⁆ = 0`, so `D'` vanishes on the derived ideal (the span of the
brackets, `LieSubmodule.lieIdeal_oper_eq_linear_span`); it also vanishes on the centre, and
`𝔤` is the sum of the two (`IsPositiveAdjointForm.exists_add_mem_center_mem_derived`). So
`D' = 0`.

`exists_eigenbasis`: an orthonormal basis `u` gives a linear isometry
`e : 𝔤 ≃ EuclideanSpace ℝ (Fin n)` with `B a c = ⟪e a, e c⟫`. The conjugate of `ad X` by `e` is
symmetric, and Mathlib's spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`) gives an
orthonormal eigenbasis, which `e⁻¹` carries back to `𝔤`.
