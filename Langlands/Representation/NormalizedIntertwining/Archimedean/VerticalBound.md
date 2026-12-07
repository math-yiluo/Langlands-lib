# Orders of zeros bounded along a vertical line

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.VerticalBound`.

Complex analysis in one variable used to show that a meromorphic family has no pole at a
point where its matrix coefficients stay bounded along a vertical line. For entire functions
`f` and `D = (z - z₀)^m D₁`, a bound `|f(z₀ + iy)| ≤ K |D(z₀ + iy)|` for small real `y ≠ 0`
forces `f = (z - z₀)^m f₁` with `f₁` entire, so that `f / D = f₁ / D₁` near `z₀`.

## Main results

- `eq_zero_of_eventually_eq_zero`: an entire function that vanishes near one point vanishes
  everywhere (identity theorem).
- `exists_order_factor`: an entire function `D` that does not vanish identically is, near any
  `z₀`, of the form `(z - z₀)^m g(z)` with `g` analytic at `z₀` and `g(z₀) ≠ 0`
  (`AnalyticAt.analyticOrderAt_eq_natCast`).
- `exists_entire_quotient`: such a local factorization of an entire `f` is global:
  `f = (z - z₀)^m f₁` with `f₁` entire and `f₁(z₀) = g(z₀)`. The function `f₁` is
  `f(z)/(z - z₀)^m` away from `z₀` and `g(z₀)` at `z₀`.
- `tendsto_vertical`, `tendsto_vertical_punctured`: `y ↦ z₀ + iy` tends to `z₀`, and to the
  punctured neighbourhood of `z₀`, as `y → 0`, `y ≠ 0`.
- `eventually_vertical_ne_zero`: an entire function that does not vanish identically is
  nonzero at `z₀ + iy` for all small `y ≠ 0`.
- `exists_entire_quotient_of_vertical_bound`: if `D = (z - z₀)^m D₁` with `D₁` continuous and
  `|f(z₀ + iy)| ≤ K |D(z₀ + iy)|` for all small `y ≠ 0`, then `f = (z - z₀)^m f₁` with `f₁`
  entire.

## Proof of `exists_entire_quotient_of_vertical_bound`

If `f` vanishes near `z₀` it vanishes everywhere and `f₁ = 0`. Otherwise `f` has a finite order
`p` at `z₀`: `f = (z - z₀)^p g` near `z₀` with `g(z₀) ≠ 0`. If `p ≥ m`,
`exists_entire_quotient` applied to `(z - z₀)^{p-m} g` gives `f₁`. If `p < m`, dividing the
bound by `|y|^p` gives `|g(z₀ + iy)| ≤ K |y|^{m-p} |D₁(z₀ + iy)|` for small `y ≠ 0`. As
`y → 0` the left side tends to `|g(z₀)| > 0` and the right side to `0`, a contradiction.

## Origin

Standard facts on zeros of holomorphic functions of one variable. They are used to show that a
normalized intertwining operator which is bounded along the imaginary axis has no pole there,
the step behind the remark of J. Arthur, *Intertwining operators and residues I. Weighted
characters*, J. Funct. Anal. 84 (1989), printed p. 50, that for unitary `π` the weighted
characters built from the normalized operators are regular at imaginary `λ`, by the adjoint
rule (R4) of Theorem 2.1.
