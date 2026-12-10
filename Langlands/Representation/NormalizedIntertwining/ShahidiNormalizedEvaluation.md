# Shahidi's operator against the normalized numerator, for any Borel structure

This module restates the p-adic normalization identity `ShahidiFlatNormalizedComparisonStatement` of the module `ShahidiFlatNormalizedComparison` (proved there as `shahidiFlatNormalizedComparison`) in a form that applies to a measurable structure and a measure given by other means. The motivating case is a completion `F_v` of a number field, whose Borel structure comes from the completion topology. That topology is equal, but not definitionally equal, to the canonical topology of the p-adic field.

The setting is that of `ShahidiFlatNormalizedComparison`: a p-adic field `F` with its canonical topological data `T₀`, smooth representations `π₀` of `GL_{m+1}(F)` and `π₁` of `GL_{n+1}(F)`, the two blocks `π = (π₀, π₁)` of Shahidi's shape, the interchange `τ` of the two blocks, and the balanced parameter `b z`. Mathematically this is the two-block case of the normalization of intertwining operators by Rankin–Selberg `L`- and `ε`-factors (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1, p. 607).

## Definition

- `balancedNormalizedValue π₀ π₁ P z g f`: for a rational family `P` of operators `I(π, ·) → I(τπ, τ ·)`, a parameter `z`, a point `g` and a section `f` of Shahidi's model at `z`, the value at `g`, in Shahidi's swapped tensor order (`balancedShahidiTargetEvaluation`), of `P.num (b z)` applied to `f` transported to the block picture (`balancedShahidiSourceEquiv`).

## Results

- `exists_shahidiTargetEval_eq_normalized`: assume the hypotheses of `ShahidiFlatNormalizedComparisonStatement`: central characters `ω`, pair factors `L`, `e` of the inversion (`IsInversionPairFactors`), a self-dual presentation `P₀` of the unnormalized operators, and the cleared identity between `P` and `P₀`. Let `mF` be a measurable structure on `F` equal to the Borel structure of the canonical topology. Let `μ` be a left-invariant measure on the `(n+1) × (m+1)` matrices, heterogeneously equal to the rectangular product `rectangularMeasure ν (n+1) (m+1)` of the self-dual measure `ν` (the two measures live on the same type with possibly different measurable structures), with modulus-scaling property `hμ`. Then `c = (ω₀(−1)^{n+1})⁻¹` is nonzero, and there is `a` such that for `Re z > a`, every section `f` in the convergence domain of `μ` and every `g`,

  `(normalizingDenominator(b z) · P.denAt (b z)) • (Shahidi's operator for μ applied to f)(g) = (c · normalizingNumerator(b z)) • balancedNormalizedValue π₀ π₁ P z g f`.

- `balancedNormalizedValue_flat`: under the same hypotheses on `P`, `z ↦ P.denAt (b z)` is entire, and for every flat family `f` of source sections (`IsFlatShahidiSourceFamily`) and every `g`, `z ↦ balancedNormalizedValue π₀ π₁ P z g (f z)` is a finite sum `∑ h_i(z) • w_i` with fixed vectors `w_i` and entire coefficients `h_i`.

## Proofs

For `exists_shahidiTargetEval_eq_normalized`, substituting the equation `mF = borel` replaces the given measurable structure by the canonical Borel structure. The heterogeneous equality of measures then becomes an equality and `μ` is replaced by the rectangular product measure. The claim is now the second clause of `shahidiFlatNormalizedComparison`, evaluated at the underlying section of `f`. The modulus-scaling, smoothness and measurability arguments agree with those used there by proof irrelevance.

`balancedNormalizedValue_flat` is the third and fourth clauses of `shahidiFlatNormalizedComparison`, written with `balancedNormalizedValue`.
