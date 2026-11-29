# Minor weights and the height on `GL_n` over a nonarchimedean local field

Lean module: `Langlands.BaseChange.GeneralLinearSchwartzWeights`, namespace
`Langlands.BaseChange`. The module defines a weight and a height on `GL_n(F)` for which the
Library's level spaces `HarishChandraSchwartz.levelSubmodule` and the Schwartz space
`HarishChandraSchwartz.schwartzSubmodule` (module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`) describe the Harish-Chandra Schwartz
space of `GL_n(F)`, and proves that the pair satisfies the Library's
`HarishChandraSchwartz.TranslationWeights` (module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.Translations`).

## Setting

`F` is a field with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`, of
any characteristic, and `|·|` is the residue-normalized absolute value
`LocalField.residueNormalizedAbsoluteValue F` (module `Langlands.LocalField.ResidueNormalization`),
an ultrametric absolute value with `|ϖ| = q⁻¹` for a uniformizer `ϖ` and residue cardinality `q`.
`GL_n(F)` is the Library's `GeneralLinear n F`, the units of the matrix ring. Minors are
`Archimedean.CompoundMinorProduct.minor A s t`, the determinant of the submatrix of `A` with rows
`s` and columns `t`, both `d`-element subsets of `Fin n` listed in increasing order (module
`Langlands.Representation.Archimedean.CompoundMinorProduct`).

## Definitions

- `entryNorm F n A = max_{i,j} |A i j|` (as `⨆ i j`), for a square matrix `A`.
- `minorNorm F n d A = max_{s,t} |minor A s t|` over `d`-element subsets `s, t` of `Fin n` (as
  `⨆ s t`); it is `0` when `n < d`, the index type being empty.
- `minorSphericalWeight F n y = ∏_{0 < d < n} |det y|^{d/n} / minorNorm F n d y` for
  `y ∈ GL_n(F)`, the exponent `d/n` being a real power. For `n = 1` the product is empty and the
  weight is `1`.
- `matrixHeight F n y = log max(entryNorm F n y, entryNorm F n y⁻¹)`.

## Relation to Waldspurger's `Ξ` and `σ`

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, literature ID `waldspurger-2003-plancherel` (printed
page numbers; the PDF page is the printed page minus 234). In I.1, printed p. 242, a fixed
algebraic embedding `τ : G → GL_n(F)` with `τ(K) ⊂ GL_n(𝒪)` gives
`‖g‖ = sup_{i,j} sup(|a_ij|, |b_ij|)` for `τ(g) = (a_ij)` and `τ(g)⁻¹ = (b_ij)`, and
`σ(g) = log ‖g‖`. For `G = GL_n(F)` and `τ` the identity, `matrixHeight` is this `σ`.

The weight is a stand-in for Waldspurger's `Ξ` (II.1, printed p. 250). The following facts are
mathematical background; this module does not prove them. Every minor of a matrix in `GL_n(𝒪)` is
integral, so, by the submultiplicativity proved below, `minorSphericalWeight` is bi-invariant
under `K = GL_n(𝒪)`. At a diagonal `m = diag(ϖ^{λ_1}, …, ϖ^{λ_n})` with `λ_1 ≥ ⋯ ≥ λ_n`, which is
the shape of the points of Waldspurger's closed chamber `M̄₀⁺` (I.1, printed p. 240) for the upper
triangular Borel subgroup `P₀`, the largest `d × d` minor is the product of the `d` largest
`|ϖ^{λ_i}|`, and the product defining the weight equals
`q^{-(1/2) Σ_{i<j} (λ_i - λ_j)} = δ₀(m)^{1/2}`, with `δ₀` the modulus of `P₀`. Lemma II.1.1
(printed p. 251) gives `C₁ δ₀(m)^{1/2} ≤ Ξ(m) ≤ C₂ δ₀(m)^{1/2} (1 + σ(m))^d` on `M̄₀⁺`, and the
Cartan decomposition `G = ⋃ K m K`, `m ∈ M̄₀⁺` (I.1 (4), printed p. 241) and the bi-invariance of
`Ξ`, `σ` and the weight under `K` extend these bounds to all of `G`. Consequently a function
satisfies Waldspurger's seminorm bounds `ν_r(f) < ∞` (III.6, printed p. 271) for all `r` with
`Ξ` exactly when it does with `minorSphericalWeight`, and the two choices give the same level
spaces `C_H` and the same Schwartz space `C(G)`.

## Results

- `residueNormalizedAbsoluteValue_sum_le`: the ultrametric bound `|∑_{i ∈ s} x_i| ≤ C` when
  `|x_i| ≤ C` for all `i ∈ s` and `0 ≤ C` (induction on the finite set).
- `entryNorm_nonneg`, `le_entryNorm`, `entryNorm_le`: basic bounds for the supremum over the finite
  index set (Mathlib's `Real.iSup_nonneg`, `le_ciSup`, `Real.iSup_le`).
- `entryNorm_mul_le`: `entryNorm (A * B) ≤ entryNorm A * entryNorm B`, from the ultrametric bound
  for the entries of a product.
- `entryNorm_one`: `entryNorm 1 = 1` for `0 < n`.
- `minorNorm_nonneg`, `le_minorNorm`, `minorNorm_le`: the same bounds for `minorNorm`.
- `minorNorm_mul_le`: `minorNorm d (A * B) ≤ minorNorm d A * minorNorm d B`. The Cauchy–Binet
  formula `Archimedean.CompoundMinorProduct.minor_mul` writes a minor of `A * B` as
  `∑_u minor A s u * minor B u t`, and the ultrametric bound applies.
- `minor_one_self`: the identity matrix has minor `1` at each pair `(s, s)`
  (`Archimedean.CompoundMinorProduct.minor_diagonal`).
- `minorNorm_pos`: for `y ∈ GL_n(F)` and `d ≤ n`, `0 < minorNorm d y`. Choose a `d`-element
  subset `s`; the minor of `y * y⁻¹ = 1` at `(s, s)` is `1`, so `1 ≤ minorNorm d y *
  minorNorm d y⁻¹` by `minorNorm_mul_le`.
- `abs_det_pos`, `minorSphericalWeight_pos`: the weight is positive on `GL_n(F)`.
- `exists_minorSphericalWeight_mul_le`: for `g₁, g₂` there is `C` with
  `minorSphericalWeight (g₁ y g₂) ≤ C * minorSphericalWeight y` for all `y`. Writing
  `y = g₁⁻¹ (g₁ y g₂) g₂⁻¹`, `minorNorm_mul_le` gives
  `minorNorm d y ≤ minorNorm d g₁⁻¹ * minorNorm d (g₁ y g₂) * minorNorm d g₂⁻¹`, and
  `|det (g₁ y g₂)|^{d/n} = |det g₁|^{d/n} |det y|^{d/n} |det g₂|^{d/n}`; multiply over `d`.
- `one_le_max_entryNorm`: for `0 < n`, `1 = entryNorm (y * y⁻¹) ≤ entryNorm y * entryNorm y⁻¹`, so
  `1 ≤ max (entryNorm y) (entryNorm y⁻¹)`.
- `entryNorm_zero_dim`, `matrixHeight_zero_dim`: in rank `0` the norms and the height vanish.
- `matrixHeight_nonneg`, `matrixHeight_mul_le`: `σ ≥ 0` and `σ(g h) ≤ σ(g) + σ(h)`, the latter
  from `entryNorm_mul_le` applied to `g h` and to `(g h)⁻¹ = h⁻¹ g⁻¹` and from `Real.log_mul`.
- `translationWeights`: `TranslationWeights (minorSphericalWeight F n) (matrixHeight F n)`. The
  fields are positivity of the weight, nonnegativity of the height, the translation bound with
  exponent `d = 0` from `exists_minorSphericalWeight_mul_le`, and the height translation bound
  from the published `HarishChandraSchwartz.heightTranslationBound_of_le_add`.

The definitions and proofs are derived: the height is Waldspurger's `σ` for the standard
embedding, and the weight is the closed formula for `δ₀^{1/2}` on the chamber, written through
minors so that it is defined on all of `GL_n(F)`.
