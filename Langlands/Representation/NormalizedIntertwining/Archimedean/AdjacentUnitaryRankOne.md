# Holomorphy of adjacent normalized operators at unitary points

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryRankOne`.

Fix an archimedean parameter system `S` for `F` (`ℝ` or `ℂ`). The module proves the rank-one
case of the first assertion of Mœglin–Waldspurger §I.1 (3): for irreducible admissible
unitarizable blocks `π` and an adjacent transposition `τ = (i j)`, `j = i + 1`, the normalized
operator `N(τ, π, ·)` is holomorphic at every `s` with `Re(s_i - s_j) = 0`. The other exponents
are arbitrary.

## Main results

- `exists_normalizedPresentation_of_entire`: let `P` be a normalized presentation of
  `N(σ, π, ·)` with admissible target blocks, let `ε`-factors be entire, and let `den` be entire
  with `P.den t ≠ 0 ≠ den t` for some `t`. Suppose that for every `f ∈ I(π, 0)_K`, `k` and `m`
  there is an entire `G` with `P.den t · G(t) = den t · (P.chartNumerator t (compact picture of f))(k)(m)`
  wherever `P.den t ≠ 0 ≠ den t`. Then some normalized presentation `P'` has `P'.den = den`
  and the same values as `P` wherever both denominators are nonzero.
- `chartNumerator_eq_compactRestriction`: the chart numerator at the compact picture of `f` is
  the compact picture of `P.num t (changeExponents 0 t f)`.
- `exists_ne_zero_and_ne_zero`: two entire functions on `ℂ^m` that do not vanish identically
  have a common nonzero.
- `exists_normalizedPresentation_translate`, `exists_normalizedPresentation_translate'`: a
  normalized presentation `P` of `N(τ, π, ·)` and a shift `u` with `u_i = u_j` give a normalized
  presentation with denominator `t ↦ P.den (t - u)` (the second version allows any `σ` equal to
  `τ`).
- `exists_chartNumerator_bound`: assume `AdjointFor F S` and `NormalizedCocycleFor F S`, let
  `h_i` be invariant positive skew forms on the blocks, `P` a normalized presentation of
  `N(σ, π, ·)` and `Q` one of `N(σ⁻¹, σπ, ·)`. For every `f₀ ∈ I(π, 0)_K`, `k₀` and `m₀` there is
  `K` with `|P.chartNumerator t (compact picture of f₀) (k₀)(m₀)| ≤ K |P.den t|` at every `t`
  with all exponents imaginary, `P.den t ≠ 0` and `Q.den (σt) ≠ 0`.
- `adjacentUnitaryHolomorphy_of`: `AdjacentUnitaryHolomorphyFor F S` holds if `AdjointFor F S`
  and `NormalizedCocycleFor F S` hold, every family of irreducible admissible blocks has
  normalized presentations for every permutation, the `ε`-factors of `S` are entire, the
  numerators `normalizingNumerator S σ ds` do not vanish identically, and every unitarizable
  block (`S.IsUnitarizable`) carries an invariant positive form that is skew under the real Lie
  algebra.

## Proofs

*Renormalization.* `MeromorphicFamily.exists_of_continuation` (module
`Archimedean.ExponentContinuation`) is applied to the values `P.value t` on the open set where
`P.den` and `den` do not vanish. Its finite-dimensionality hypothesis comes from
`MeromorphicFamily.exists_finiteDimensional_chartNumerator_range`. The defining identity of a
normalized presentation holds for the new presentation on that open set and extends to every
parameter by `MeromorphicFamily.weighted_num_eq_of_nonempty_open`.

*Translation.* By `normalized_shift_cleared` (module `Archimedean.ShiftInvariance`),
`P.den t · χ(t - u) = P.den(t - u) · χ(t)` for the chart numerators `χ`, so the renormalization
applies with `den = P.den(· - u)` and `G = χ(· - u)`.

*The bound.* Forms `H₀`, `H` with the product property come from `exists_leviForm` (module
`Archimedean.LeviTensorForm`). The chart numerators of `f₀` lie in a finite-dimensional space
`L`. Its preimage `V` under the injective compact picture of `I(σπ, 0)_K` is finite-dimensional,
so `exists_sq_le_pairing` (module `Archimedean.CompactPairing`) bounds point values on `V` by
the compact pairing. At admissible `t` the vector with compact picture
`P.den(t)⁻¹ χ(t)` lies in `V`. Its compact pairing equals that of `f₀` by `pairing_value_eq`
(module `Archimedean.UnitaryIsometry`), which does not depend on `t`.

*The rank-one theorem.* Write `ℓ t = t_i - t_j` and `z₀ = s_i - s_j`, so `Re z₀ = 0`.
1. Take normalized presentations `P` of `N(τ, π, ·)` and `Q` of `N(τ⁻¹, τπ, ·)`.
2. Translate `P` by a `u` with `u_i = u_j` so that it is regular at a point `s''` with
   `Re s''_l = 0` for `l ≠ i`. The line `λ(z) = s'' + (z - ℓ s'') e_i` then satisfies
   `ℓ(λ z) = z`, and `λ(z)` has all exponents imaginary when `Re z = 0`. The function
   `D(z) = P'.den(λ z)` is entire and does not vanish at `ℓ s''`.
3. Translate `Q` likewise so that `D_Q(z) = Q'.den(τ λ(z))` does not vanish identically.
4. For small real `y ≠ 0`, `D` and `D_Q` do not vanish at `z₀ + iy` (`eventually_vertical_ne_zero`),
   so `exists_chartNumerator_bound` bounds every chart coefficient `n(z)` of `P'` along `λ` by
   `K |D(z)|` there.
5. Write `D = (z - z₀)^m D₁` with `D₁(z₀) ≠ 0` (`exists_order_factor`, `exists_entire_quotient`).
   Then `n = (z - z₀)^m n₁` with `n₁` entire (`exists_entire_quotient_of_vertical_bound`).
6. By shift invariance the chart coefficients of `P'` at `t` and at `λ(ℓ t)` agree after
   clearing denominators. So `P'.den t · n₁(ℓ t) = D₁(ℓ t) · χ(t)(k)(m)` where `ℓ t ≠ z₀`, and by
   the identity theorem everywhere. The renormalization with `den t = D₁(ℓ t)` gives a
   normalized presentation whose denominator at `s` is `D₁(z₀) ≠ 0`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed pp. 607–608: the first assertion of (3), for which MW refer to Shahidi
  and to Arthur, and properties (1) and (4).
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal. 84
  (1989), Theorem 2.1 (R2), (R3), (R4), printed pp. 28–29, and the remark on printed p. 50:
  unitarity on the imaginary axis from (R2) and (R4) gives regularity there, and induction in
  stages (R3) reduces to the transposition of two blocks. The proof here makes this argument
  explicit for MW's normalization, with shift invariance in place of induction in stages and a
  one-variable order argument in place of the general regularity statement.
