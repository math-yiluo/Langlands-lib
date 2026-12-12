# Chart norm pairs vanish off the scalar norm condition

The module `Langlands.BaseChange.Unitary.SimilitudeChartNormVanishing` proves the last clause of
`ChartSatakeComparison` for a `SimilitudeChartDatum`, assuming `ProductSatakeInjectivity D`.
The assumption says that the product Satake transform is injective on spherical functions. The
clause concerns chart norm pairs `f, φ` for the normalized chart torus Haar measures
`chartTorusHaar₀`, `chartTorusHaarₑ`. Such an `f` vanishes at every ordinary chart point `γ`
that does not satisfy `ScalarNormCondition c γ`.

In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285), the matching
functions on the similitude groups with constrained multiplier are supported on the norms. The
Lean proof twists by a character of the multiplier orders, as follows.

## Characters

- `rationalCircleCharacter` (definition): the character `r ↦ exp (2πi r)` of `ℚ/ℤ`
  (`AddCircle (1 : ℚ)`), as an additive map to `Additive ℂˣ`.
- `rationalCircleCharacter_eq_zero`: this character is injective. If `exp (2πi r) = 1`, then
  `r` is an integer.
- `exists_character_ne_one Λ ha`: let `Λ` be a subgroup of a commutative group `A` and let `a`
  lie outside `Λ`. Then some character `ω : A →* ℂˣ` is trivial on `Λ` with `ω a ≠ 1`. Mathlib's
  `CharacterModule.exists_character_apply_ne_zero_of_ne_zero` supplies a `ℚ/ℤ`-valued character
  of `A ⧸ Λ` that is nonzero at the class of `a`; the proof composes it with
  `rationalCircleCharacter`.

## Chart data

- `SimilitudeChartDatum.character_torusNorm_eq_one D c hΦ ω hω t ht`: let `ω` be a character of
  the multiplier orders `Multiplicative (I → ℤ)` that is trivial on `normOrdLattice D c`. Let `t`
  be an extension torus point with a nonzero Satake coefficient of the spherical extension `Φ`
  of a chart function. Then `ω` is trivial at the multiplier orders of the torus norm of `t`.
  The nonzero coefficient gives a chart torus point `t'` with the Cartan cocharacter of `t`
  (`satakeCoefficientₑ_eq_zero`, `multiplierOrdₑ_mem_iff`). The torus norms of `t` and `t'`
  differ by a point of the product level (`cartanOrd₀_torusNorm_eq`,
  `torusι₀_inv_mul_mem_K₀`), so their multipliers have the same orders. The multiplier of the
  norm of `t'` is the scalar norm of an extension chart multiplier (`ν₀_torusNorm`).
- `SimilitudeChartDatum.eq_zero_of_not_scalarNormCondition D hinj c hF hΦ h γ hγ`: the clause
  itself. Let `F` and `Φ` be the spherical extensions of `f` and `φ`, and let `h` say that
  `f, φ` is a chart norm pair for the normalized chart torus measures. Let `γ` be an ordinary
  chart point with `¬ScalarNormCondition c γ`. Then `f γ = 0`. The proof runs as follows.
  1. `F, Φ` is a product norm pair (`isChartNormPair_iff`).
  2. The multiplier orders of `ν₀ γ` lie outside `normOrdLattice D c`
     (`scalarNormCondition_of_mem_normOrdLattice`). Choose `ω₁` trivial on that lattice and
     nontrivial at them (`exists_character_ne_one`), and let `ω = ω₁ ∘ multiplierOrdHom₀`.
     This `ω` is trivial on the multipliers of the product level (`multiplierOrd₀_ν₀_of_mem_K`).
  3. Let `H = multiplierTwistTest ω F`, the function `x ↦ F x (ω (ν₀ x) - 1)`. It is
     bi-invariant under the product level. For each unramified character `χ`, its Satake
     transform is `S₀ F (χ ω') - S₀ F χ`, where `ω' = ω ∘ ν₀ ∘ ι₀`
     (`satakeTransform₀_multiplierTwist`).
  4. By the product norm pair, both terms are extension Satake transforms of `Φ`. They agree,
     since `ω'` is trivial at the torus norm of every extension torus point with nonzero
     coefficient (`character_torusNorm_eq_one`).
  5. Hence `H` has zero Satake transform, and `H = 0` by `hinj`. Since `ω (ν₀ γ) ≠ 1`, this
     gives `F γ = 0`, and `f γ = F γ` (`IsChartSphericalExtension.apply_of_mem`).

The clause in `ChartSatakeComparison` also assumes that `γ` is regular. The proof does not use
regularity.
