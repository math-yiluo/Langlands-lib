# Coefficients of tempered representations of `GL_n` against the Iwasawa exponent

This module, in the namespace `Langlands.TemperedIwasawaBound`, proves that every smooth
coefficient of a tempered representation of `GL_{m+1}(F)`, `F` a `p`-adic field, decays at least
like `δ_B^{1/2 - ε}` evaluated at the torus part of the Iwasawa decomposition, for every
`0 < ε ≤ 1/2`:

```text
theorem exists_coefficient_le (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (htemp : F.canonicalTopologicalData.IsTempered ρ)
    {π : F.Carrierˣ} (hπ : FML.ord F.Carrier (π : F.Carrier) = 1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (v : V) (ℓ : SmoothDual ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : GeneralLinear (m + 1) F.Carrier,
      ‖ℓ.1 (ρ g v)‖ ≤ C * (LocalField.residueCardinality F.Carrier : ℝ) ^
        (-(1 / 2 - ε) * (CartanQuotient.degree (iwasawaExponent hπ g) : ℝ))
```

Here `iwasawaExponent hπ g` is the exponent `μ` of `g = u ϖ^μ k` (`u` upper unipotent,
`k ∈ GL_{m+1}(𝒪)`, `ϖ^μ = diag(π^{μ_a})`), `CartanQuotient.degree μ = ∑_{i<j} (μ_i - μ_j)`, and
`q^{-degree μ}` is the modulus `δ_B(ϖ^μ)` of the upper Borel subgroup. The field carries the
topology, valuative relation and local-field structure of its canonical topological data, installed
as local instances. The constant depends on `v`, `ℓ` and `ε`, not on `π`.

A bound of this shape is the input for dominating intertwining integrals of induced tempered
representations by spherical functions: the right-hand side is a character of the Iwasawa
exponent, so it is the absolute value of a vector in an unramified principal series.

## Proof

1. **Central character and exponents.** Temperedness gives a unitary central character
   (`UnitaryCentralCharacter`, from the definition of `IsTempered` with a Haar measure on the
   central quotient) and admissibility. With the scalar character `ω`, the tempered exponent
   criterion `glTemperedExponentCriterion` turns temperedness into the weak exponent hypothesis
   `WeakCartanBound.WeakExponentHypothesis`.
2. **Cartan bound.** With `R = q^{ε/(m+1)} > 1`, `WeakCartanBound.exists_coefficient_bound` gives
   `C > 0` with `‖ℓ(ρ(k₁ ϖ^λ k₂) v)‖ ≤ C · sqrt(δ(λ)) · R^{height λ - 1}` for every normalized `λ`
   and all `k₁, k₂` in the integral subgroup.
3. **Cartan decomposition and Kostant.** For `g`, the Library Cartan decomposition
   `Cartan.exists_cartan`, for the uniformizer `LocalFactor.PadicAbelian.uniformizerUnit` of the
   Cartan representatives (of order one by `ord_cartanUniformizer`), writes
   `g = k₁ ϖ^λ k₂` with `λ` decreasing. `IwasawaCartan.iwasawaExponent_eq_of_ord_eq_one` replaces
   `π` by this uniformizer in the Iwasawa exponent, and `IwasawaCartan.degree_iwasawaExponent_le`
   gives `degree μ ≤ degree λ`.
4. **Normalization modulo the centre.** Put `c₀ = λ_last` and `λ' = λ - c₀`, which is normalized
   (decreasing, nonnegative, with last entry zero). Then `ϖ^λ = ϖ^{λ'} · (π^{c₀} I)`, the scalar
   commutes with everything and acts by the unitary `ω(π^{c₀})`, so
   `‖ℓ(ρ(g) v)‖ = ‖ℓ(ρ(k₁ ϖ^{λ'} k₂) v)‖`. The integral subgroups of the two sources agree
   (`discreteValuation_integer`, `mem_cartanMaximalCompact`), so step 2 applies to `λ'`.
5. **Comparison of majorants.** Let `D = degree λ' = degree λ` (`degree_sub_const`). Then
   `sqrt(δ(λ')) = q^{-D/2}` and `R^{height λ' - 1} = q^{(ε/(m+1)) ∑_i |λ'_i|}`. Since `λ'` is
   normalized, every `|λ'_i| ≤ λ'_0 = λ'_0 - λ'_last ≤ D` (`sub_last_le_degree`), so
   `∑_i |λ'_i| ≤ (m+1) D`. Hence the exponent of `q` is at most `-D/2 + εD`, and with
   `degree μ ≤ D` and `1/2 - ε ≥ 0` it is at most `-(1/2 - ε) degree μ`.

## Relation to the literature

That tempered matrix coefficients are bounded by `Ξ^{1-ε}`-type majorants, with `Ξ` Harish-Chandra's
spherical function, goes back to Harish-Chandra; a standard majorant is
`Ξ(g) ≤ C δ_B^{1/2}(a)(1 + σ(a))^d` on the Cartan chamber. The bound here uses instead the
pointwise majorant `δ_B^{1/2 - ε}` of the Iwasawa torus part, which is the form in which it
enters integrals over unipotent radicals. It is derived from the Library's Cartan bound and the
`GL_n` Kostant inequality, and uses no estimate of `Ξ`.

## Dependencies

Imports: `Langlands.Representation.Exponents.WeakCartanCoefficientBound` (step 2),
`Langlands.Group.GL.IwasawaCartanComparison` (step 3),
`Langlands.Representation.Classification.TemperedExponentProof` (`glTemperedExponentCriterion`),
`Langlands.LocalField.PadicResidueNormalization` (the residue cardinality of the canonical data)
and `Langlands.Group.GL.CartanProof` (`Cartan.exists_cartan`).
