# The nilradical coefficient determinant and the space of its translates

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K = R.maximalCompact`, positive involution `†` (`R.dagger`) and trace form `B = traceForm`, and let
`P` be a parabolic pair with nilradical `𝔫 = P.nilradical`, inducing subgroup
`Z_G(A) N = P.inducingSubgroup` and zero Levi subgroup `M = P.zeroLeviSubgroup`. Fix the chosen
real basis `n₁, …, n_N` of `𝔫` (`P.nilradicalBasis`, `N = dim 𝔫`). This module constructs the
function

`φ(x) = det [B(Ad(x) nᵢ, nⱼ†)]ᵢⱼ`  (`P.nilradicalCoeffDet`)

on `G` and the finite-dimensional space `P.nilradicalCoeffSpace j` spanned by the left translates
`x ↦ φ(g⁻¹ x)^{2j}`, `g ∈ G`. Its members are continuous and smooth, the space is stable under left
translation, and its members transform on the right under `Z_G(A) N` by the character
`det(Ad(s)|𝔫)^{2j} = e^{4jρ(H(s))}`. This is the finite-dimensional space used to shift the
exponent of a principal series in the module `MinimalPrincipalSeriesShiftProof`.

The function `φ` is the matrix coefficient `x ↦ ⟨Λ^N Ad(x) (n₁ ∧ ⋯ ∧ n_N), n₁† ∧ ⋯ ∧ n_N†⟩` of the
top exterior power of `𝔫` inside `Λ^N 𝔤`. It plays the role of the coefficient `g ↦ y(g v)` in the
proof of Proposition 5.5.5 of Wallach, *Real Reductive Groups I* (1988), printed p. 155, where `y`
spans the line annihilating `𝔫 E` in a finite-dimensional module `E`. The module works with the
determinant directly, so it needs no exterior powers or highest weight theory.

## Results

### Translates and products

- `funLeftTranslate g`: left translation `f ↦ f(g⁻¹ ·)`, an algebra endomorphism of `G → ℂ`, with
  `funLeftTranslate_mul` and `funLeftTranslate_one`.
- `Submodule.prod_mem_pow_card`: a product of `#s` members of a submodule `M` of a commutative
  algebra lies in `M ^ #s`.
- `RealReductiveGroup.map_funLeftTranslate_adCoeffSpan_le`,
  `RealReductiveGroup.funLeftTranslate_mem_adCoeffSpan_pow` and
  `RealReductiveGroup.finiteDimensional_adCoeffSpan_pow`: the powers `adCoeffSpan ^ n` of the span
  of the matrix coefficients of the adjoint action (module `AdjointCoefficientAlgebra`) are
  finite-dimensional and stable under left translation.

### The determinant `φ`

- `ParabolicPair.nilradicalCoeffMatrix x`: the matrix `C(x) = [B(Ad(x) nᵢ, nⱼ†)]`, and
  `ParabolicPair.nilradicalCoeffDet x = det C(x)`.
- `ParabolicPair.nilradicalCoeffMatrix_mul` and `ParabolicPair.nilradicalCoeffDet_mul`: for
  `s ∈ Z_G(A) N`, `Ad(s)` preserves `𝔫` (`ParabolicPair.ad_nilradicalBasis`), so `C(x s) = Aᵀ C(x)`
  with `A` the matrix of `Ad(s)|𝔫`, and `φ(x s) = det(Ad(s)|𝔫) φ(x)`. The character
  `det(Ad(s)|𝔫)` is `P.nilradicalDet` of the module `NilradicalDeterminant`.
- `ParabolicPair.nilradicalCoeffMatrix_inv_mul` and `ParabolicPair.nilradicalCoeffDet_inv_mul`: for
  `m ∈ K ∩ Z_G(A) N`, `Ad(m)` commutes with `†`
  (`RealReductiveGroup.ad_dagger_of_mem_maximalCompact`, module `ParabolicCompactLevi`), so
  `C(m⁻¹ x) = C(x) A` and
  `φ(m⁻¹ x) = φ(x) det(Ad(m)|𝔫)`.
- `ParabolicPair.nilradicalCoeffDet_one_ne_zero`: `φ(1) ≠ 0`. The matrix `C(1)` is the Gram matrix
  of the basis `n` for the form `(a, b) ↦ B(a, b†)`, which is positive definite; the proof shows
  that a real vector in the kernel of `C(1)` gives an element `X = Σ vⱼ nⱼ` with `B(X, X†) = 0`,
  hence `X = 0`.
- `ParabolicPair.nilradicalCoeffDet_mem_adCoeffSpan_pow`: by the Leibniz expansion of the
  determinant, `φ` lies in `adCoeffSpan ^ N`.

### The space of translates of `φ^{2j}`

- `ParabolicPair.nilradicalCoeffSpace j`: the complex span of `x ↦ φ(g⁻¹ x)^{2j}`, `g ∈ G`.
  It lies in `adCoeffSpan ^ (N · 2j)` (`ParabolicPair.nilradicalCoeffSpace_le_adCoeffSpan_pow`),
  so it is finite-dimensional (`ParabolicPair.finiteDimensional_nilradicalCoeffSpace`), and in the
  algebra of matrix coefficients, so its members are continuous and smooth along the one-parameter
  subgroups of `G` (`ParabolicPair.continuous_of_mem_nilradicalCoeffSpace`,
  `ParabolicPair.isSmoothAlong_of_mem_nilradicalCoeffSpace`).
- `ParabolicPair.funLeftTranslate_mem_nilradicalCoeffSpace_of_mem`: the space is stable under left
  translation.
- `ParabolicPair.mem_nilradicalCoeffSpace_mul`: every member satisfies
  `f(x s) = det(Ad(s)|𝔫)^{2j} f(x)` for `s ∈ Z_G(A) N`.
- `ParabolicPair.nilradicalDet_pow_two_mul`: `det(Ad(s)|𝔫)^{2j} = e^{4jρ(H(s))}`, where `H(s) ∈ 𝔞`
  is the `𝔞`-coordinate of the `Z_G(A)`-component of `s`; this is `ParabolicPair.nilradicalDet_sq`
  (`det(Ad(s)|𝔫)² = e^{4ρ(H(s))}`) raised to the power `j`.
- `ParabolicPair.mem_nilradicalCoeffSpace_mul_of_mem_zeroLevi`: members are right invariant under
  the elements of `M` in `Z_G(A) N`, because `det(Ad(m)|𝔫)² = 1` for `m ∈ M`
  (`ParabolicPair.nilradicalDet_sq_eq_one`).
- `ParabolicPair.funLeftTranslate_nilradicalCoeffDet_pow`: `φ^{2j}` is left invariant under
  `K ∩ M`.
- `ParabolicPair.funLeftTranslate_nilradicalCoeffDet_pow_self_ne_zero`: the translate
  `x ↦ φ(g⁻¹ x)^{2j}` does not vanish at `x = g`.
