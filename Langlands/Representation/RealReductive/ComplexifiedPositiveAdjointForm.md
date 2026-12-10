# The complexification of a Lie algebra with a positive adjoint form

Module `Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm`, namespace
`Langlands.Algebra.IsPositiveAdjointForm`.

Let `𝔤` be a finite-dimensional real Lie algebra with a positive adjoint form `B`, `θ`
(`Langlands.Algebra.IsPositiveAdjointForm B θ`), and `𝔤_ℂ = ℂ ⊗[ℝ] 𝔤` with the bracket
`⁅a ⊗ x, b ⊗ y⁆ = a b ⊗ ⁅x, y⁆`. The module transfers the results of
[PositiveAdjointFormDerivation](PositiveAdjointFormDerivation.md) to `𝔤_ℂ`.

## Real and imaginary parts

- `reTensor 𝔤`, `imTensor 𝔤 : ℂ ⊗[ℝ] 𝔤 →ₗ[ℝ] 𝔤`: `a ⊗ x ↦ Re a • x` and `a ⊗ x ↦ Im a • x`
  (`reTensor_tmul`, `imTensor_tmul`).
- `one_tmul_re_add_I_tmul_im`: `w = 1 ⊗ Re w + i ⊗ Im w`.
- `reTensor_lie_tmul`, `imTensor_lie_tmul`, `reTensor_tmul_lie`, `imTensor_tmul_lie`: the real
  and imaginary parts of `⁅w, 1 ⊗ y⁆` are `⁅Re w, y⁆` and `⁅Im w, y⁆` (and similarly on the left).
- `ext_one_tmul`: complex-linear maps out of `ℂ ⊗[ℝ] 𝔤` agreeing on the `1 ⊗ x` are equal.
- `lie_one_tmul_of_mem_center`: for `z` central in `𝔤`, `1 ⊗ z` is central in `𝔤_ℂ`.

## Statements

- `exists_eq_ad_of_complex_derivation`: a complex derivation `D` of `𝔤_ℂ` with `D (1 ⊗ z) = 0`
  for every central `z ∈ 𝔤` is `ad (1 ⊗ y₁ + i ⊗ y₂)` for some `y₁`, `y₂ ∈ 𝔤`.
- `lie_eq_zero_of_ad_commute`: if `Y = 1 ⊗ y₁ + i ⊗ y₂` and `ad Y` commutes with `ad (1 ⊗ X)`,
  then `⁅Y, 1 ⊗ X⁆ = 0`.
- `exists_complex_eigenbasis`: for `X` with `θ X = X`, there are a basis `b` of `𝔤_ℂ` and real
  numbers `μ` with `⁅1 ⊗ X, b i⁆ = μ i • b i` and
  `⁅1 ⊗ X, ⁅b i, b j⁆⁆ = (μ i + μ j) • ⁅b i, b j⁆`.

## Proofs

For `exists_eq_ad_of_complex_derivation`, the real-linear maps `D₁ = Re ∘ D ∘ (1 ⊗ ·)` and
`D₂ = Im ∘ D ∘ (1 ⊗ ·)` of `𝔤` are derivations (by `⁅1 ⊗ x, 1 ⊗ y⁆ = 1 ⊗ ⁅x, y⁆` and the
compatibility of `Re`, `Im` with brackets by `1 ⊗ y`) vanishing on the centre. By
`exists_eq_ad_of_derivation`, `D₁ = ad y₁` and `D₂ = ad y₂`. Then
`D (1 ⊗ x) = 1 ⊗ ⁅y₁, x⁆ + i ⊗ ⁅y₂, x⁆ = ⁅1 ⊗ y₁ + i ⊗ y₂, 1 ⊗ x⁆`, and `ext_one_tmul` extends this
to all of `𝔤_ℂ`.

For `lie_eq_zero_of_ad_commute`, the Leibniz rule gives `⁅⁅Y, 1 ⊗ X⁆, v⁆ = 0` for all `v`. The
real and imaginary parts of `⁅Y, 1 ⊗ X⁆` are `⁅y₁, X⁆` and `⁅y₂, X⁆`, and taking real and
imaginary parts of `⁅⁅Y, 1 ⊗ X⁆, 1 ⊗ u⁆ = 0` shows that both are central. Central brackets
vanish (`lie_eq_zero_of_mem_center`).

For `exists_complex_eigenbasis`, take the real eigenbasis `v` of `exists_eigenbasis` and its base
change `b i = 1 ⊗ v i` (`Algebra.TensorProduct.basis`). In `𝔤`, the Leibniz rule gives
`⁅X, ⁅v i, v j⁆⁆ = (μ i + μ j) • ⁅v i, v j⁆`, and `1 ⊗ (r • x) = (r : ℂ) • (1 ⊗ x)`.
