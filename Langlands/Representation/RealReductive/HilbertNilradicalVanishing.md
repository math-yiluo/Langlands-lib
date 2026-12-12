# Harish-Chandra modules spanned by negative root vector images vanish

This module proves the analytic core of the nilradical quotient theorem: in inner
type, for a minimal parabolic pair `P₀` with split part `𝔞`, an irreducible
admissible Harish-Chandra module of a Hilbert representation `π`, with `K`
acting unitarily, is not spanned by the vectors `dπ(Y) z` with `Y` in a root space
`𝔤_{-β}`, `β` a positive root. The proof is conditional on two Library
statements, taken as hypotheses: `CoefficientAsymptoticsStatement` (chamber
expansions of `Z(𝔤)`-finite `K`-bifinite functions, with finitely many leading
exponents and the growth criterion) and `ChamberExpansionVanishingStatement`
(an expansion whose exponents lie in `S − ℕΔ⁺` for a finite set `S` and whose sum
vanishes on the open chamber has zero polynomials).

## Expansions

* `ofReal_apply`, `add_apply`, `sub_apply`, `ofReal_add`: evaluation rules for
  complex linear forms on `𝔞`.
* `nonneg_of_mem_closure`: a sum of positive roots is nonnegative on the closed
  positive chamber.
* `mem_exponents_of_polynomial_ne_zero`: if a coefficient polynomial of an
  expansion is nonzero, its exponent is an exponent of the expansion, because a
  nonzero complex polynomial does not vanish at all real points
  (`MvPolynomial.funext_set` with the infinite set of reals in each variable).
* `re_le_of_mem_exponents`: if a function `f` with a chamber expansion
  satisfying the growth criterion obeys `|f(k₁ exp(H) k₂)| ≤ C e^{η(H)}` on the
  closed chamber, then `Re ν(H) ≤ η(H) + ρ(H)` there for every exponent `ν`.
  The growth criterion bounds the real parts of the leading exponents `μ` by
  `η + ρ`, and every exponent is `μ − η'` with `η'` a sum of positive roots,
  nonnegative on the chamber.
* `combination E Ei c γ a`: for expansions `E`, `Eᵢ` (finitely many `i`),
  scalars `cᵢ`, linear forms `γᵢ` and a fixed argument `a`, the expansion with
  polynomials `E.polynomial ν a − Σᵢ cᵢ Eᵢ.polynomial (ν + γᵢ) a`. Its terms
  (`combination_term`) are those of `E` minus `Σᵢ cᵢ e^{-γᵢ(H)}` times the
  terms of `Eᵢ` shifted by `γᵢ`; `combination_polynomial` evaluates the
  polynomials.
* `exists_pos_le_positiveRoots`: some `m > 0` satisfies `m ≤ β(H₀)` for all
  positive roots `β` at the regular element `H₀` of `P₀`.
* `apply_one_eq_zero_of_polynomial_eq_zero`: if all polynomials of a chamber
  expansion of a continuous function `f` vanish at the argument `(1, 1)` of
  `K × K`, then `f(1) = 0`: `f(exp(t H₀)) = 0` for `t > 0` and `f` is
  continuous at `1`.

## Coefficients of Harish-Chandra vectors

* `coefficient π x w`: the matrix coefficient `g ↦ ⟨x, π(g) w⟩`;
  `splitCoefficient_eq` relates it to the coefficient on `𝔞`, and
  `continuous_coefficient` gives continuity.
* `norm_action_compact`: `K` acts isometrically.
* `isKBifiniteFunction_coefficient_of_compactUnitary`: the coefficient of two
  `K`-finite vectors is `K`-bifinite. With `A`, `B` the spans of the `K`-orbits
  of `x` and `y` and a basis `eᵢ` of `A`, every translate
  `g ↦ ⟨x, π(k₁ g k₂) y⟩ = ⟨π(k₁⁻¹) x, π(g) π(k₂) y⟩` lies in the
  finite-dimensional sum of the images of the maps
  `b ↦ (g ↦ ⟨eᵢ, π(g) b⟩)` on `B`.
* `exists_expansion`: the coefficient of two Harish-Chandra vectors has a
  chamber expansion with finitely many leading exponents satisfying the growth
  criterion. It is `Z(𝔤)`-finite (`isEnvelopingCenterFinite_of_admissible`, with
  inner type making `Z(𝔤)` act through `K`-invariants, and
  `isEnvelopingCenterFiniteFunction_coefficient`) and `K`-bifinite, so the
  asymptotics statement applies.
* `exists_norm_coefficient_le`: the bound of `exists_coefficient_bound` (module
  on the split growth) in the form `|⟨x, π(k₁ exp(H) k₂) w⟩| ≤ A ‖x‖ ‖w‖ e^{η(H)}`,
  moving `k₁` and `k₂` onto the vectors.

## The vanishing theorem

`false_of_mem_span_negativeRootVectors`: under the asymptotics and vanishing
statements, inner type, `P₀` minimal, `π` admissible with `K` unitary and the
Harish-Chandra module irreducible, the assumption that every Harish-Chandra
vector lies in the span of the vectors `dπ(Y) z` with `Y ∈ 𝔤_{-β}`, `β > 0`,
is contradictory.

Proof. Pick a nonzero Harish-Chandra vector `v₀`, the regular element `H₀` and
`m > 0` with `m ≤ β(H₀)` for all positive roots. Let `η`, `A` be the uniform
bound. Let `E` be the expansion of `⟨v₀, π(·) v₀⟩`. Since this coefficient is
`‖v₀‖² ≠ 0` at `1`, some polynomial `E.polynomial ν₁ (1, 1)` is nonzero. Choose
`k` with `k m > η(H₀) + ρ(H₀) − Re ν₁(H₀)`. By the iterated shift
(`splitCoefficient_mem_shiftSpan`),

`⟨v₀, π(exp H) v₀⟩ = Σᵢ cᵢ e^{-γᵢ(H)} ⟨xᵢ, π(exp H) wᵢ⟩`

with `γᵢ` sums of positive roots and `γᵢ(H₀) ≥ k m`. Let `Eᵢ` be the expansions
of the coefficients on the right. By `re_le_of_mem_exponents`, every exponent
`ν` of every `Eᵢ` satisfies `Re ν(H₀) ≤ η(H₀) + ρ(H₀)`. The combined expansion
`D = combination E Eᵢ c γ (1, 1)` has exponents in `S − ℕΔ⁺`, `S` the finite union
of the leading exponents of `E` and the `Eᵢ`, and its sum vanishes on the open
chamber, so all its polynomials vanish by the vanishing statement. At `ν₁` this
gives an `i` with `Eᵢ.polynomial (ν₁ + γᵢ) (1, 1) ≠ 0`; then `ν₁ + γᵢ` is an
exponent of `Eᵢ`, and
`Re ν₁(H₀) + k m ≤ Re ν₁(H₀) + γᵢ(H₀) ≤ η(H₀) + ρ(H₀)`, contradicting the choice
of `k`.

## Origin

This is the asymptotic proof that `X ≠ 𝔫̄ X` for an irreducible Harish-Chandra
module `X` and a minimal parabolic: if `X = 𝔫̄ X`, matrix coefficients would
decay along the positive chamber faster than any exponential, which their
asymptotic expansions forbid. Compare the proof of Casselman's subrepresentation
theorem in W. Casselman and D. Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, Duke Math. J. 49 (1982), 869–930,
8.16–8.21, pp. 912–914. The
route here replaces the uniform finite set of exponents used there by the uniform
growth bound of the split growth module and the vanishing statement for
expansions.
