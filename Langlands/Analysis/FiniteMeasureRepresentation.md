# Functionals bounded by finitely many supremum norms are sums of integrals

The declarations are in `Langlands.Analysis.FiniteMeasureRepresentation`. The module proves a representation theorem for linear functionals dominated by supremum norms of continuous functions on a compact space.

## Main result

Let `X` be a compact Hausdorff space with a measurable structure for which it is a Borel space, `V` a complex vector space, `ι` a finite type, `L : ι → V →ₗ[ℂ] C(X, ℂ)` and `Φ : V →ₗ[ℂ] ℂ`. Assume that for some real `C`, every `v : V` and every real `B` with `‖L i v x‖ ≤ B` for all `i` and `x`, `‖Φ v‖ ≤ C * B`.

`exists_measures` gives measures `ν i s` on `X` (`i : ι`, `s : Fin 4`), each with `IsFiniteMeasure`, such that for every `v`

```
Φ v = ∑ i, ∑ s, coeff s * ∫ x, L i v x ∂(ν i s),
```

where `coeff = ![1, -1, -I, I]`. Equivalently, `Φ v = ∑ i (∫ L i v dα_i − i ∫ L i v dγ_i)` for the finite signed measures `α_i = ν i 0 − ν i 1` and `γ_i = ν i 2 − ν i 3`.

## Proof

- **Real coordinates.** `part s z` is `Re z, −Re z, Im z, −Im z` for `s = 0, 1, 2, 3`, and `realCoordinates L : V →ₗ[ℝ] (ι × Fin 4 → C(X, ℝ))` sends `v` to the family `x ↦ part s (L i v x)`. For a family `y`, `posPart y` is the family of positive parts `y j ⊔ 0`. In the sup norm of `C(X, ℝ)` and the product norm, `y j x ≤ ‖posPart y‖` (`le_norm_posPart`), `‖posPart (y + w)‖ ≤ ‖posPart y‖ + ‖posPart w‖` (`norm_posPart_add_le`) and `posPart (c • y) = c • posPart y` for `c ≥ 0` (`posPart_smul`). Since `|z| ≤ |Re z| + |Im z|`, `‖L i v x‖ ≤ 2 ‖posPart (realCoordinates L v)‖`.
- **Dominated extension.** The real part `ℓ = Re ∘ Φ` vanishes on the kernel of `realCoordinates L` (the hypothesis with `B = 0`), so it defines a linear functional on the range. On the range, `ℓ ≤ N` for the sublinear functional `N y = 2 max(C, 0) ‖posPart y‖`. The dominated Hahn–Banach theorem (Mathlib's `exists_extension_of_le_sublinear`) extends it to `Λ` on `ι × Fin 4 → C(X, ℝ)` with `Λ ≤ N`.
- **Positivity.** For `g ≥ 0`, the family `Pi.single j (−g)` has zero positive part, so `Λ (Pi.single j (−g)) ≤ 0`; the coordinate functional `g ↦ Λ (Pi.single j g)` is therefore nonnegative on nonnegative functions.
- **Riesz–Markov–Kakutani.** `exists_measure_of_nonneg` represents such a functional on `C(X, ℝ)` as integration against a finite measure: it transfers the functional to compactly supported functions (`CompactlySupportedContinuousMap.continuousMapEquiv`) and uses Mathlib's `RealRMK.rieszMeasure` and `RealRMK.integral_rieszMeasure`. Summing over the coordinates (`Finset.univ_sum_single`) gives `Λ y = ∑ j ∫ y j dμ_j`.
- **Complex combination.** With `a_s = ∫ L i v dμ_(i,s)`, the real part is `ℓ v = ∑ i (Re a_0 − Re a_1 + Im a_2 − Im a_3)` (`integral_complex_re`, `integral_complex_im`). Complex linearity of `Φ` and of the `L i` gives `Φ v = ℓ v − i ℓ (i v)`, and the identity `(Re a_0 − Re a_1 + Im a_2 − Im a_3) − i(−Im a_0 + Im a_1 + Re a_2 − Re a_3) = a_0 − a_1 − i a_2 + i a_3` finishes the proof.

## Origin

The result is internal to the Library and serves to turn a functional bounded by finitely many derivative norms on a compact group into a finite-order distribution. The argument is the standard representation of bounded functionals on `C(X)` through Hahn–Banach extension and the Riesz–Markov–Kakutani theorem, both used in the form of the Mathlib declarations named above. The dominating functional is chosen so that the extension is positive, which avoids a Jordan decomposition of functionals.
