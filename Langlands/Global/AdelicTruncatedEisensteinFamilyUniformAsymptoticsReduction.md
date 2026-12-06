# Truncated Eisenstein families: reduction of the uniform asymptotics

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsReduction`,
namespace `Langlands.Global`. It proves that
[`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`](AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement.md)
follows from three propositions:

- [`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`](AdelicTruncatedEisensteinFamilyRemainderPolyExpStatement.md):
  for one maximal compact subgroup `K` with the four conditions of the target, and for a compact
  set `C` of pairs of full imaginary parameters with equal central components lying in the
  holomorphy domains `DE ∩ DM` and `DE' ∩ DM'` (`DE`, `DE'` for the Eisenstein combinations,
  `DM`, `DM'` for the coefficients in the expansions of the intertwined inducing vectors), there
  are one finite set `A` of real linear forms, one bound `l` and
  one threshold `c₀` with the following property. At each pair `x ∈ C` at which every
  denominator of the main term is nonzero, the difference between the truncated inner product
  `J(T)` and its main term `M(T)` agrees, for every `T` beyond `c₀`, with a polynomial
  exponential `∑_k P_k(T) e^{λ_k(T)}` in `T`, whose exponent real parts lie in `A` and whose sum
  of `deg P_k + 1` over the summands is at most `l`. The number of summands, the degrees and the
  exponents themselves may vary with `x`. Each element of `A` is a nonzero combination of simple
  roots with nonpositive coefficients.
- [`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`](AdelicTruncatedEisensteinFamilyLocallyUniformL2Statement.md):
  for every such `K` and every compact set `C` of coordinates with `i e(x) ∈ DE` for all `x ∈ C`,
  the truncations `Λ^T E(i e(x))` are square integrable. Their `L²` norms are bounded uniformly
  for `x ∈ C` and `T` in a compact set (in linear coordinates) of sufficiently regular truncation
  parameters.
- [`LocalTruncatedEisensteinFamilyJointMeasurabilityStatement`](AdelicTruncatedEisensteinFamilyJointMeasurabilityStatement.md):
  for every such `K` and every compact set `C` of coordinates with `i e(x) ∈ DE` for all
  `x ∈ C`, there is a threshold such that for every truncation parameter `T` beyond it the map
  `(x, q) ↦ Λ^T E(i e(x))(q)` is almost everywhere strongly measurable for the product of
  Lebesgue measure restricted to `C` and the quotient measure on `G(F) \ G(𝔸)¹`.

The module proves the reduction and does not prove any of the three propositions.

## Contents

- `complexParameterPairing_parameterConj` from `AdelicTruncatedEisensteinFamilyMainTermSplittingExponents`: `⟨λ̄, H⟩ = conj ⟨λ, H⟩` for the complex pairing
  between complex character parameters and real character duals.
- `AdelicGroupPoints.weylParameter_parameterConj` from `LocalWavePacketMainTermWeylSets`: the parameter map `λ ↦ wλ` commutes with complex
  conjugation.
- `re_complexParameterPairing_eq_zero`: if `λ̄ = -λ`, then `⟨λ, H⟩` has real part `0` for
  every `H`.
- `parameterConj_weylParameter_add_imaginary`: for imaginary parameters `λ = i m` and
  `λ' = i m'`, the parameter `Λ = wλ + w'λ̄'` satisfies `Λ̄ = -Λ`.
- `norm_integral_mul_conj_le`: for square integrable `f`, `g` with `∫ |f|² ≤ B₁` and
  `∫ |g|² ≤ B₂`, one has `|∫ f ḡ| ≤ (B₁ + B₂)/2`.
- `localTruncatedEisensteinFamilyUniformAsymptotics_of` (**the reduction**):
  ```
  LocalTruncatedEisensteinFamilyRemainderPolyExpStatement →
  LocalTruncatedEisensteinFamilyLocallyUniformL2Statement →
  LocalTruncatedEisensteinFamilyJointMeasurabilityStatement →
  LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement
  ```

## Proofs

The pairing lemmas are proved on pure tensors `s ⊗ χ` (`TensorProduct.inductionOn`), where
conjugation acts by `s ↦ s̄` and the pairing is `s · χ(H)` with `χ(H)` real. For the last
parameter lemma, `parameterConj_imaginaryParameter` gives `\overline{i m} = -(i m)`, and
conjugation is additive.

The integral bound follows from `|f ḡ| = |f| |g| ≤ (|f|² + |g|²)/2` and
`norm_integral_le_of_norm_le`. The functions `|f|²`, `|g|²` are integrable by
`memLp_two_iff_integrable_sq_norm`.

**The reduction.** Fix `F`, `G`, the maximal split torus `i` and the generic cocharacter `ν`.
The remainder proposition supplies `K` together with its four conditions. The other two
propositions hold for every `K` with these conditions, so they apply to this `K`.

*Part 2 (uniform asymptotics).* Fix the data of part 2: two holomorphic Eisenstein families `E`,
`E'`, given beyond a regularity threshold by combinations `∑_l b_l(λ) E(v_l, λ)` of Eisenstein
series induced from square-integrable forms `v_l` (Lapid's `A²_P`), the real-linear coordinate
isomorphisms `e = e_J` and `e' = e_{J'}` onto the real parameter spaces, the cone generators
`gen_j` (positive on all simple roots) and the compact set `C` of pairs `x = (x₁, x₂)` with equal
central components, `i e(x₁) ∈ DE ∩ DM` and `i e'(x₂) ∈ DE' ∩ DM'`. The proof applies
`Langlands.Analysis.exists_cone_decay_of_polyExp_remainder` (module
[`Langlands.Analysis.PolynomialExponentialRemainderDecay`](../Analysis/PolynomialExponentialRemainderDecay.md))
with:

- walls `Δ` the simple roots (`simpleFinset`), evaluated on `V T` by `eval T`;
- `good x` meaning `x ∈ C` and all denominators of the main term nonzero at `x`;
- `J_x(T) = ∫ Λ^T E(i e(x₁)) · conj Λ^T E'(i e'(x₂)) dμ_Q` and `M_x(T)` the main term;
- `l₀ = ∑_S |Ω(S)| |Ω'(S)|`, the number of summands of the main term.

The three hypotheses of the decay lemma are checked as follows.

1. *Main term.* Each summand of the main term has the form `a e^{⟨Λ, H⟩} b / d` with `H`
   linear in `T`. Its exponent has real part `0` by `re_complexParameterPairing_eq_zero` and
   `parameterConj_weylParameter_add_imaginary`. So it lies in `PE_{≤ 1}` of the exponents with
   real part `0` (`isPolyExpWithin_mul_exp_mul_div`), and the main term lies in `PE_{≤ l₀}` by
   `IsPolyExpWithin.sum`.
2. *Remainder.* The remainder proposition gives, for each good `x`, a polynomial exponential
   `∑_k P_k e^{λ_k}` that agrees with `J_x - M_x` beyond the threshold. Its exponents have real
   parts in `A`.
3. *Bounds on compact sets.* Put `φ(y) = ∑_j y_j gen_j` (`Fintype.linearCombination`). For a
   compact set `U` of cone coordinates beyond the threshold `max c₂ c₃`, the `L²` proposition,
   applied to `E` over the first projection of `C` and to `E'` over the second, bounds
   `∫ |Λ^T E|²` by `B₁` and `∫ |Λ^T E'|²` by `B₂` for `T ∈ φ(U)`. Then
   `norm_integral_mul_conj_le` bounds `|J_x(T)|` by `(B₁ + B₂)/2`.

The decay lemma gives `δ > 0`, `B` and `t₀`, common to all good `x`. For each `τ` in the cone
with `∑_j τ_j ≥ t₀`, the point `φ(τ)` is beyond the threshold. The `L²` proposition at the
compact set `{τ}` then gives the square integrability of both truncations, for every `x ∈ C`.
The bound `|J_x(φ(τ)) - M_x(φ(τ))| ≤ B e^{-δ ∑_j τ_j}` is proved only for the `x ∈ C` at which
every denominator of the main term is nonzero, which is the scope of the target statement.

*Part 3 (square integrability).* Fix a compact set `C` of coordinates with `i e(x) ∈ DE` for all
`x ∈ C`; both inputs are applied to this `C`. The joint measurability proposition gives a
threshold `c₁`.
The `L²` proposition gives a threshold `c₂` and is applied with `k = 1` and the linear map
`φ(y) = y₀ T`, at the compact set `{1}`. For every `T` beyond `max c₁ c₂` this yields almost
everywhere strong measurability of `(x, q) ↦ Λ^T E(i e(x))(q)` for the product of Lebesgue
measure restricted to the compact set `C` and the quotient measure on `G(F) \ G(𝔸)¹`, square
integrability of each `Λ^T E(i e(x))`, and a bound on `∫ |Λ^T E(i e(x))|²` uniform in `x ∈ C`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), pp. 309–331 (registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), §4, Lemma 3, p.317, and the end of
§7, p.325. There Lapid derives the exponential decay of the difference between a truncated inner
product and its main term from the polynomial exponential form of the difference and a bound on
a box. The proof here follows that route, with two changes:

- the box bound comes from the `L²` bounds through the inequality `|∫ f ḡ| ≤ (∫|f|² + ∫|g|²)/2`;
- the main term is removed by the split form of Lemma 3 rather than bounded separately.

Uniformity over the compact set `C` holds because, at the pairs of `C` where every denominator
of the main term is nonzero, the exponent real parts lie in one common finite set `A`, the sum of
`deg P_k + 1` over the summands has one common bound and the threshold is common, and because the
`L²` bounds are uniform on the two compact projections of `C`. Lapid also covers parameter pairs at which
a denominator of the main term vanishes, by extending the main term smoothly (§7, p.325). The
decay bound here is stated and proved only at pairs where all these denominators are nonzero.
