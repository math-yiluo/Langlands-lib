# Reduction of the splitting of constant terms of Eisenstein series

The module `Langlands.Global.AdelicEisensteinConstantTermPartsReduction` reduces
`EisensteinConstantTermPartsStatement` (module `Langlands.Global.AdelicEisensteinConstantTermPartsStatement`;
Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, (12),
(13), Lemma 6 and Corollary 2, pp.322–323) to the continuation of relative Eisenstein series on
the imaginary axis and to the six propositions of
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`. It states the reduction as
`EisensteinConstantTermPartsReductionStatement` and proves it in
`eisensteinConstantTermPartsReduction`. It does not prove
`RelativeEisensteinImaginaryContinuationStatement` or the six propositions.

## Setting

The target statement is quantified over a number field `F`, a connected reductive group scheme `G`
over `F` with a maximal split torus `i : T → G` and a generic cocharacter `ν`, the standard
parabolic family `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, a maximal
compact subgroup `K` with the Iwasawa property for every standard parabolic and maximal compact
Levi pullbacks, root reflection data `D`, a closed matrix representation `rho`, smoothness of
`G`, Levi retractions, an Eisenstein family `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` on `P = P_J` with
square-integrable `v_l`, meromorphic in coordinates with domain `DE`, the Weyl points `w S t` with
their parameter maps `wpar S t`, and the expansions
`∑_l b_l(λ) M(w_t, λ) v_l = ∑_a coeff S t a λ · ψ S t a` with square-integrable `ψ S t a` and
coefficients meromorphic with domain `DM`. For `Q = P_SQ` the main part is
`M_Q(λ) = ∑_{S ⊆ SQ} ∑_{t reduced for SQ} ∑_a coeff S t a λ · Erel SQ S t a (wpar S t λ)` (Lapid's
(12)) and the remainder is `ℰ_Q(λ) = E(λ)_Q − M_Q(λ)`. The page of the target statement describes
its data and conclusion in full.

## The reduction

`EisensteinConstantTermPartsReductionStatement` is the implication

    RelativeEisensteinImaginaryContinuationStatement →
      EisensteinFamilyImaginaryAutomorphyStatement →
      EisensteinPartsRegularExpansionStatement →
      EisensteinPartsConstantTermMeromorphyStatement →
      PolynomialOrbitRegularContinuationStatement →
      BruhatLabelRealPartStatement →
      BruhatSlopeContractionStatement →
      EisensteinConstantTermPartsStatement

The first hypothesis is the meromorphic continuation of a relative Eisenstein series
`E^Q_{P_S}(ψ, ·)` with holomorphy and automorphy on the imaginary axis, for one presentation of
`P_S` inside `Q` (`NestedLeviParabolic`). The other six are, in order: automorphy of the
Eisenstein family at imaginary points of `DE` (Lapid, Proposition 6; Bernstein–Lapid,
Theorem 2.3 (1)); the expansion at regular parameters of the constant terms of `M_Q` and `ℰ_Q`
along `R ⊆ Q` as sums of polynomial orbits with Bruhat labels (Lapid, Proposition 4, (12), (13));
the meromorphy of these constant terms with a domain containing the imaginary points of
`DE ∩ DM`; the passage from such a regular expansion to a point of holomorphy; the real parts of
Bruhat labels (Lapid, Lemma 6); and a Hermitian norm for which every Bruhat slope is a
contraction (the ball of Lapid, Corollary 2).

## Helper lemmas

The namespace `EisensteinConstantTermPartsReduction` contains:

- `relativeSeries_congr`: the summability and the value of the relative series of a presentation
  `t` of `P_L` inside `P_J` depend on `t` only through the morphism `t.inclusion ≫ fam.p J`,
  which equals `fam.p L` for every presentation (the field `inclusion_comp` of
  `StandardParabolicFamily.NestedLeviParabolic`).
- `twist_relativeSeries_of_eq`: when `P_J = P_L`, the relative coset space is a single point, so
  the relative series of a twist `φ_μ` of a left `U_L(𝔸) M_L(F)`-invariant function converges
  and equals `φ_μ` (`StandardParabolicFamily.fullPiece_series`).
- `exists_relativeContinuation`: from `RelativeEisensteinImaginaryContinuationStatement`, for
  `P_L ⊆ P_J` and a square-integrable `ψ`, a continuation `E` with a domain `D` containing the
  imaginary axis, meromorphic in coordinates, equal to the convergent relative series of every
  presentation on a regular region, automorphic on `P_J` at imaginary parameters, and equal to
  the twist `ψ_μ` at imaginary `μ` when `P_J = P_L`. When `P_J ≠ P_L`, it applies the hypothesis
  to the presentation given by `StandardParabolicFamily.standardNestedLeviParabolic` and transfers the regular-region clause to
  every presentation by `relativeSeries_congr`. When `P_J = P_L`, it takes `E` to be the twist
  itself with domain the whole space: the twist is entire in `μ`
  (`IsIwasawaCompact.differentiable_heightPower`, `isMeromorphicInCoordinatesOn_univ`), equals
  the relative series by `twist_relativeSeries_of_eq`, and is automorphic at imaginary `μ` by
  `parameterTwistAutomorphy`.
- `exists_common_budget`: given finitely many indices, each with a budget `kb` and finite sets
  `A`, `B` of forms satisfying a property that is monotone in `kb`, `A` and `B`, with all forms
  "good" and a fixed `z ∉ B`, the sum of the budgets and the unions of the sets serve all indices
  at once (induction on the finite set).
- `exists_nat_bound`: a real function on a finite type is bounded by a natural number.

## Proof of `eisensteinConstantTermPartsReduction`

Fix the data of the target. The Iwasawa property of `K` for the standard parabolic with no simple
roots is the one for the minimal parabolic.

1. **Relative series.** For every `SQ`, `S`, `t`, `a` with `P_S ⊆ Q = P_SQ`,
   `exists_relativeContinuation` with `L = P_S`, `J = Q` and `ψ = ψ S t a` gives `Erel SQ S t a`
   and `DR SQ S t a`; for `P_S ⊄ Q` they are `0` and `∅`. This gives clause 1 of the target.
   Clause 2 is the case `SQ = S`, where `finsetIndex S = idx S` and the helper returns the twist.
2. **Bruhat data.** `bruhat R` is chosen for every standard `R` by
   `StandardParabolicFamily.nonempty_standardBruhatConstantTermData`. The six propositions are
   applied to `Erel`, `DR` and `bruhat`; the slope contraction gives `m` and `e0`.
3. **Automorphy.** Let `λ = i x ∈ DE ∩ DM`. `E(λ)` is automorphic on `G` by
   `EisensteinFamilyImaginaryAutomorphyStatement`. Each `wpar S t λ` is imaginary
   (`weylParameter_imaginaryParameter`), so each `Erel SQ S t a (wpar S t λ)` is automorphic on
   `Q`, and so is `M_Q(λ)` as a linear combination (`automorphicSubmodule`). `E(λ)_Q` is
   automorphic on `Q` by the Library theorem `constantTermAutomorphy`, and `ℰ_Q(λ)` is a
   difference of two elements of `automorphicSubmodule`.
4. **One pair `(Q, R)`.** Fix `SQ ⊆ Δ_0` and a standard `R = P_S ≤ Q`.
   `EisensteinPartsRegularExpansionStatement` gives a radius `R₀`, a degree `n`, main labels
   `L_k λ + c_k` (`k < m_M`) for `M_Q` and remainder labels (`k < m_E`) for `ℰ_Q`, each a
   Bruhat label. `EisensteinPartsConstantTermMeromorphyStatement` gives the domain `D'`.
   - For each label, `BruhatLabelRealPartStatement` gives a form `a_k = ∑_α y_α α` with
     `y_α ≤ 0` that is the real part of `L_k λ + c_k − ρ_R` and of the corresponding
     `truncatedInnerProductExponent`, for every imaginary `λ`. For a remainder label `a_k ≠ 0`:
     if `a_k = 0`, then `sβ` lies in the subgroup generated by `Δ_0^R ⊆ SQ` for all
     `β ∈ Δ_0^P`, which the remainder labels exclude.
   - `BruhatSlopeContractionStatement` gives `‖e0 (L_k λ)|_T‖ ≤ ‖e0 λ|_T‖`.
   - The budget `kb` bounds `m_M (n + 1)`, `m_E (n + 1)` and natural bounds of the finitely many
     norms `‖e0 (c_k − ρ_R)|_T‖` (`exists_nat_bound`); `AM` and `AE` are the images of the
     forms `a_k` of the main and remainder labels.
   - At `λ₀ = i x ∈ DE ∩ DM`, `constantTermAutomorphy` makes the constant terms of `M_Q(λ₀)` and
     `ℰ_Q(λ₀)` along `R` automorphic on `R`, and the Library theorem
     `automorphicExponentDecomposition` writes each as a finite sum of functions with
     unnormalized exponents. `PolynomialOrbitRegularContinuationStatement`, applied with the
     regular expansion and `λ₀ ∈ D'`, writes each as `∑_j f_j` with polynomial orbits whose
     exponents `ν_j` are values `L_k λ₀ + c_k` and with `∑_j (d_j + 1) ≤ m_{M|E} (n + 1) ≤ kb`.
   - For `ν_j = L_k λ₀ + c_k`, the real-part clauses hold with `a_k`, and
     `‖e0 (ν_j − ρ_R)|_T‖ ≤ ‖e0 (L_k λ₀)|_T‖ + ‖e0 (c_k − ρ_R)|_T‖ ≤ ‖e0 λ₀|_T‖ + kb` by
     linearity of restriction and the triangle inequality. For the remainder, the Bruhat-label
     data of label `k` give the cell `s`, the index `l`, the exponent decomposition, `μ`, and the
     condition that some `sβ` is outside the subgroup generated by `SQ`.
5. **All pairs.** The standard indices form a finite type (subsets of the finite set of simple
   relative roots, `IsSplitTorus.finite_simpleRelativeRoots`). `exists_common_budget` over
   `Δ_0.powerset × StandardIndex` gives one `kb`, `AM`, `AE` for all pairs, with every form of
   nonpositive coefficients and `0 ∉ AE`; for pairs with `R ⊄ Q` the property is vacuous.

The proof of the main theorem runs with `maxHeartbeats 1600000`.

## Sources

* E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331: Proposition 4 (p.321); (12),
  (13) and Lemma 6 (p.322); Corollary 2 (p.323); Proposition 6 (p.329).
* J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234, Theorem 2.3 (1).
