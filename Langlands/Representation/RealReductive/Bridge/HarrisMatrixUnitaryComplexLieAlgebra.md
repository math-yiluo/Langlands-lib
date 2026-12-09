# The complexified Lie algebra of `⁰G` for `U(n - 1, 1)` as `𝔤𝔩_n(ℂ)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryComplexLieAlgebra`,
namespace `Langlands.RealReductive`.

Root spaces, compact roots and Harish-Chandra modules of a linear real reductive group live in
its complexified Lie algebra `complexLieAlgebra = ℂ ⊗_ℝ 𝔤₀` and in the complex span `kAlgebra` of
the compact real Lie algebra `realKAlgebra = {X ∈ 𝔤₀ | X† = -X}` (module
`Langlands.Representation.RealReductive.LieAlgebra`). The Harris matrix realizations of
`U(n - 1, 1)` use the complex Lie algebra `HarrisUnitaryLieAlgebra n Unit = 𝔤𝔩_n(ℂ)` and its
compact Lie algebra `harrisUnitaryCompactLie n Unit ()`, the matrices commuting with the
signature matrix `J = signatureMatrix n (n - 1)`. This module identifies the two descriptions for
`R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`.
Throughout, `σ = harrisArchimedeanInvolution n Unit ()` is the signature adjoint
`X ↦ J X* J`, and `harrisZeroLieHom n : ℂ ⊗_ℝ 𝔤₀ → 𝔤𝔩_n(ℂ)` is the complexified inclusion of the
module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule`.

## Complexified inclusions in general

For a real Lie subalgebra `𝔩` of an associative algebra `A` over `ℂ`, with
`complexifiedInclusionLinear 𝔩 : ℂ ⊗_ℝ 𝔩 → A`, `z ⊗ X ↦ z X`:

- `exists_eq_one_tmul_add_I_tmul 𝔩 Y`: every `Y ∈ ℂ ⊗_ℝ 𝔩` is `1 ⊗ X₁ + i ⊗ X₂` for some
  `X₁, X₂ ∈ 𝔩`. A pure tensor is `z ⊗ X = 1 ⊗ (Re z) X + i ⊗ (Im z) X`, and such sums are closed
  under addition.
- `complexifiedInclusionLinear_one_tmul_add_I_tmul 𝔩 X₁ X₂`: the image of `1 ⊗ X₁ + i ⊗ X₂` is
  `X₁ + i X₂`.
- `complexifiedInclusionLinear_injective 𝔩 h`: if `i X ∈ 𝔩` forces `X = 0` for `X ∈ 𝔩`
  (`𝔩 ∩ i𝔩 = 0`), the map is injective. If `X₁ + i X₂ = 0`, then `i X₂ = -X₁ ∈ 𝔩`, so
  `X₂ = 0` and then `X₁ = 0`.
- `complexifiedInclusionLinear_surjective 𝔩 h`: if every `a ∈ A` is `X₁ + i X₂` with
  `X₁, X₂ ∈ 𝔩` (`𝔩 + i𝔩 = A`), the map is surjective.

## The case of `U(n - 1, 1)`

- `mem_zeroReductive_lieAlgebra_iff_sigma n X`: `X ∈ 𝔤₀` exactly when `σ X = -X`. This is
  `mem_zeroReductive_lieAlgebra_iff` (the matrix real form `X + σ X = 0`).
- `harrisArchimedeanInvolution_I_smul n X`: `σ (i X) = -(i σ X)`, since `σ` is
  conjugate-linear (`harrisUnitaryAdjoint_smul`).
- `eq_zero_of_I_smul_mem_zeroReductive_lieAlgebra n X hX`: `𝔤₀ ∩ i𝔤₀ = 0`. If `σ X = -X` and
  `σ (i X) = -i X`, then `i X = -i X`, so `X = 0`.
- `exists_zeroReductive_lieAlgebra_add_I_smul n a`: `𝔤₀ + i𝔤₀` is all of `𝔤𝔩_n(ℂ)`. Explicitly,
  `a = X₁ + i X₂` with `X₁ = (a - σ a)/2` and `X₂ = -i (a + σ a)/2`. Both lie in `𝔤₀`
  because `σ` is a conjugate-linear involution.
- `harrisZeroLieHom_bijective n`: hence `harrisZeroLieHom n` is bijective.
- `harrisZeroLieEquiv n`: the resulting isomorphism of complex Lie algebras
  `ℂ ⊗_ℝ 𝔤₀ ≃ 𝔤𝔩_n(ℂ)` (`LieEquiv.ofBijective`). `harrisZeroLieEquiv_apply` (simp) says that it
  is `harrisZeroLieHom n` pointwise.
- `mem_realKAlgebra_iff_mem_compactLie n X`: for `X ∈ 𝔤₀`, `X ∈ realKAlgebra` exactly when the
  matrix `X` commutes with `J`. Here `†` is the conjugate transpose
  (`clozelNoncompactUnitary_dagger`), and `X = -J X* J` with `J² = 1`
  (`signatureMatrix_sq`). So `X* = -X` gives `X = J X J`, that is `X J = J X`. Conversely,
  `X J = J X` gives `X* = -J X J = -X`.
- `sigma_mem_compactLie n hX`: the compact Lie algebra is stable under `σ`. If `X J = J X`,
  then `X* J = J X*` (`J* = J`, `signatureMatrix_star`), so `J X* J` commutes with `J`.
- `harrisZeroLieHom_mem_compactLie_iff n Y`: `harrisZeroLieHom n Y` lies in the compact Lie
  algebra exactly when `Y ∈ R₀.kAlgebra`. If `Y ∈ kAlgebra`, then `Y` lies in the complex span
  of the `1 ⊗ X` with `X ∈ realKAlgebra` (`kAlgebra_toSubmodule_eq_span`). These map to
  matrices commuting with `J` by the previous item. Conversely, write `Y = 1 ⊗ X₁ + i ⊗ X₂` and
  let `Z = X₁ + i X₂` be its image, assumed to commute with `J`. Then `σ Z = -X₁ + i X₂` also
  commutes with `J`, so `X₁ = (Z - σ Z)/2` and `X₂ = -i (Z + σ Z)/2` do too. Hence `X₁` and
  `X₂` lie in `realKAlgebra`, and `Y` lies in its base change `kAlgebra`.
