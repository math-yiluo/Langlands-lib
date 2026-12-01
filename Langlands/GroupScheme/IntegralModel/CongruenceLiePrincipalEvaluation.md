# Evaluating integral tangents at a principal congruence level

## Setting

`R` is a local domain with maximal ideal `𝔪` and fraction field `K`, `G`
is a group scheme over `Spec K` and `M : IntegralModel R K G`. Fix positive
integers `n ≤ m ≤ 2n`. The level-`m` congruence ring is
`congruenceRing R m = R ⧸ 𝔪 ^ m`. The kernel `congruenceTransitionIdeal
R h` of the transition `R ⧸ 𝔪 ^ m → R ⧸ 𝔪 ^ n` is the image of `𝔪 ^ n`.
It has square zero because `m ≤ 2n` (`congruenceTransitionAlgHom_ker_sq`).
`congruenceIdealReduction R h` maps `𝔪 ^ n` onto it.
`M.congruenceReductionToKernel h` reduces a point of the level-`n`
congruence subgroup to an `R ⧸ 𝔪 ^ m`-point of `M.group` in the kernel of
reduction modulo this square-zero ideal. For an element `i` of the ideal,
`Lie.SquareZero.tangentPoint` evaluates an `R ⧸ 𝔪 ^ m`-valued dual-number
tangent at `ε = i`.

## Definition

`congruenceTangentEvaluation h hm a`, for `a ∈ 𝔪 ^ n`, is the `R`-algebra
map `R[ε] → R ⧸ 𝔪 ^ m` that changes the coefficients of a dual number
along `R → R ⧸ 𝔪 ^ m` and then evaluates `ε` at the image of `a`
(`Lie.SquareZero.tangentEvaluation`). By
`congruenceTangentEvaluation_apply` it sends `b + c ε` to the class of
`b + c a` modulo `𝔪 ^ m`.

## Results

- `exists_congruenceReduction_eq_tangentPoint_of_span`. Let `M` be
  smooth, let `g` be a point of the level-`n` congruence subgroup and let
  `a ∈ 𝔪 ^ n` generate `𝔪 ^ n` (`𝔪 ^ n = Ideal.span {a}`). Then there is
  `X` in the integral Lie module `M.LieModule` such that the reduction of
  `g` modulo `𝔪 ^ m` is the tangent point at the image of `a` of `X` with
  coefficients changed to `R ⧸ 𝔪 ^ m`.
- `congruenceReduction_eq_tangentPoint_iff`. For a level-`n` kernel
  section `x`, `a ∈ 𝔪 ^ n` and `X ∈ M.LieModule`, the equation of the
  previous item holds exactly when the actual scheme morphisms agree:
  `Spec (R ⧸ 𝔪 ^ m) → Spec R` followed by the section `x` equals
  `Spec (congruenceTangentEvaluation h hm a)` followed by the dual-number
  point `X`. Smoothness is not assumed here.

## Proofs

For the existence statement, smoothness of `M.group` gives the additive
equivalence `Lie.SquareZero.kernelTensorAddEquiv`. It identifies the
reduction kernel modulo the square-zero ideal with
`congruenceTransitionIdeal R h ⊗[R] M.LieModule`. The private lemma
`congruenceTransitionTensor_eq_tmul_of_span` shows that every element of
this tensor product has the form `ā ⊗ X`. A pure tensor `ī ⊗ Y` has `ī`
the image of some `b ∈ 𝔪 ^ n` by `congruenceIdealReduction_surjective`.
Since `a` generates `𝔪 ^ n`, `b = c a` and `ī ⊗ Y = ā ⊗ c Y`. Sums
combine by additivity of `ā ⊗ -`. Applying the inverse equivalence and
`Lie.SquareZero.kernelTensorAddEquiv_symm_tmul` turns `ā ⊗ X` into the
tangent point of `X` at `ā`.

`congruenceReduction_eq_tangentPoint_iff` compares the underlying
morphisms of both sides. By `congruenceReductionToKernel_section`,
`baseChangeBasePointsEquiv_left` and `baseChangeSectionHom_fst`, the
reduction of `x` is `Spec (R ⧸ 𝔪 ^ m) → Spec R` followed by `x`. By
`Lie.affineMap_comp` the tangent point is `Spec` of the composite
evaluation map followed by `X`. Elements of the reduction kernel are equal
when their underlying morphisms are.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition A.5.19(3) and Remark A.5.20, printed pp. 642–643 (PDF
pp. 673–674). For integers `2n ≥ m ≥ n > 0` and a flat coefficient
algebra, A.5.19(3) gives an injective group homomorphism (A.5.1) from
the congruence quotient `G(M^n)/G(M^m)` to `(Lie(G) ⊗ M^n)/(Lie(G) ⊗ M^m)`.
It is surjective when the coefficient ring is local Henselian. In the
Library, `congruenceLieHom` is this map on level-`n` points, before
quotienting by level `m`. Remark A.5.20 writes an element of the kernel of
`G(R/M^m) → G(R/M^n)` uniquely as `ψ = e + δ` with `δ` an
`M^n/M^m`-valued derivation. It identifies `δ` with an element of
`Lie(G) ⊗ M^n/M^m`. When `𝔪 ^ n` is principal with generator `a`,
`δ = a·X` for an integral tangent `X`, and `ψ` is the evaluation
`b + c ε ↦ b + c a` of `X`. This module proves that description for the
Library's `congruenceReductionToKernel` and `tangentPoint`.
