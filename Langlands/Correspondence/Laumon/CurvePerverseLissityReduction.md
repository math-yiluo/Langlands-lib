# Reduction of Laumon's lissity criterion for perverse sheaves on a curve

Module `Langlands.Correspondence.Laumon.CurvePerverseLissityReduction`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms`
and `Langlands.Correspondence.Laumon.FourierRanks`, and proves that `LocalTermsStatement` and the
two statements of `CurvePerverseLissityInputs` imply `CurvePerverseLissityStatement` (Laumon 1987,
Lemme (2.2.1.1), p. 155).

| Declaration | Statement |
|---|---|
| `isAdicLisseSheaf_upperStar_ι_of_le` | if `(U.ι)^* F` is lisse and `W ≤ U` are opens, then `(W.ι)^* F` is lisse |
| `totalConductor_eq_zero_of_isLisseAtPoint` | granting `LocalTermsStatement`: if `K` is lisse at the closed point `z` (`IsLisseAtPoint`), then `a_z(K) = 0` |
| `isLisseAtPoint_of_isCurvePerverse` | granting `ClosedStalkVanishingStatement`: if the Weil realization of `K` is perverse, the stalk of `𝓗⁰` at `z` vanishes and `𝓗⁻¹K` is lisse on an open `U ∋ z`, then `K` is lisse at `z` |
| `curvePerverseLissityStatement_of_inputs` | `LocalTermsStatement`, `ClosedStalkVanishingStatement` and `PunctualFreeSpecializationStatement` imply `CurvePerverseLissityStatement` |
| `curvePerverseLissityStatement_of_inputStatement` | `LocalTermsStatement` and `CurvePerverseLissityInputStatement` imply `CurvePerverseLissityStatement` |

All theorems are in the universe `u` of the statements, and use only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Proof

`isAdicLisseSheaf_upperStar_ι_of_le`: the inclusion of `W` factors as `W → U → X`
(`Scheme.homOfLE_ι`), so `(W.ι)^* F` is isomorphic to the pullback of the lisse sheaf `(U.ι)^* F`
along `W → U` (`adicUpperStarComp`, `adicUpperStarCongr`), and a pullback of a lisse sheaf is
lisse (`IsAdicLisseSheaf.upperStar`, `IsAdicLisseSheaf.of_iso`).

`totalConductor_eq_zero_of_isLisseAtPoint`: on the open `U ∋ z` where all `𝓗ⁱK` are lisse, the
clause of `LocalTermsStatement` for such opens gives `r_z(K) = r(K)` and `s_z(K) = 0`, so
`a_z(K) = r(K) + s_z(K) - r_z(K) = 0`.

`isLisseAtPoint_of_isCurvePerverse`: `exists_open_isZero_of_isCurvePerverse` gives an open `V`
containing `z` (its closed points are those where the stalk of `𝓗⁰` vanishes) on which every
`𝓗ⁱK` with `i ≠ -1` restricts to zero. On `U ⊓ V`, `𝓗⁻¹K` is lisse as a restriction of a sheaf
lisse on `U`, and the other `𝓗ⁱK` are zero, hence lisse.

`curvePerverseLissityStatement_of_inputs`: fix `K` with perverse Weil realization and a closed
point `z`; write `F = 𝓗⁻¹K`, `f = dim genericStalk(F)` (the generic rank `r(F)`),
`d₋₁ = stalkDimension k ℓ X K (-1) z`, `d₀ = stalkDimension k ℓ X K 0 z` and
`sw = sheafSwan X.left ℓ F z ≥ 0` (`sheafSwan_nonneg`). The module `CurvePerverseLocalTerms` gives
`r(K) = -f`, `r_z(K) = -d₋₁ + d₀` and `s_z(K) = -sw`, so

- `r(K) - r_z(K) = (d₋₁ - f) - d₀`, and
- `a_z(K) = r(K) + s_z(K) - r_z(K) = (r(K) - r_z(K)) - sw`.

`PunctualFreeSpecializationStatement` for `i = -1`, whose hypothesis is the second half of the
lower perversity condition, gives `d₋₁ ≤ f`, and lissity of `F` near `z` when `d₋₁ = f`. Then:

- `a_z(K) ≤ r(K) - r_z(K)` because `sw ≥ 0`, and `r(K) - r_z(K) ≤ 0` because `d₋₁ ≤ f` and
  `d₀ ≥ 0`.
- If `a_z(K) = 0`, the three nonpositive terms `d₋₁ - f`, `-d₀` and `-sw` sum to zero, so
  `d₋₁ = f` and `d₀ = 0`. If `r_z(K) = r(K)`, the two nonpositive terms `d₋₁ - f` and `-d₀` sum to
  zero, with the same conclusion.
- From `d₋₁ = f` and `d₀ = 0`: `F` is lisse near `z`, so (i) holds; `K` is lisse at `z` by
  `isLisseAtPoint_of_isCurvePerverse`, which is (iv); `a_z(K) = 0` by
  `totalConductor_eq_zero_of_isLisseAtPoint`, which is (ii); and `r_z(K) = -f = r(K)`, which is
  (iii).
- (i) implies (iv) by `isLisseAtPoint_of_isCurvePerverse`, and (iv) implies (ii) by
  `totalConductor_eq_zero_of_isLisseAtPoint`.

These give `(i) ↔ (ii)`, `(ii) ↔ (iii)` and `(iv) ↔ (ii)`. The argument is Laumon's: by
[B-B-D] (4.0), as cited by Laumon on p. 155, `𝓗⁰(K)` has punctual support, `𝓗⁻¹(K)` has no
sections with punctual support and the other `𝓗ⁱ(K)` vanish, and the lemma follows from the
local terms of these two sheaves.
