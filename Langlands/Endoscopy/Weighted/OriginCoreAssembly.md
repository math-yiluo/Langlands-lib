# The support property at the origin from the Iwasawa decomposition

This module proves `Chart.OriginCore` (module `LeadingAbsoluteShift`) for any
chart that has root elements with the Iwasawa decomposition at the origin
(`Chart.RootElements.Iwasawa`, module `OriginIwasawa`). It then derives
`LeadingAbsoluteStatement` from `OriginIwasawaStatement`.

- `Chart.exists_form_ne_zero` gives an integral linear form `τ` on the characters
  that vanishes on no root of the chart. It comes from
  `ToralLeviDirection.exists_pairing_ne_zero`, applied to the perfect pairing of
  the root datum of the pinning, and is transported by `C.L.weight`.

## `Chart.originCore_of_iwasawa`

Fix `H`, `H'` and `θ₀` as in `Chart.OriginCore`, and `g` with `Ad(g⁻¹) x`
integral, where `x = expand (H + H', 0)` and `z = expand (H, 0)`.

1. **A generic refinement of `θ₀`.** Choose `N > |τ (root a)|` for all roots
   and set `θ = N • θ₀ + τ`. Then `θ` vanishes on no root. Also,
   `θ (root a) > 0` exactly when `θ₀ (root a) > 0`, or when
   `θ₀ (root a) = 0` and `τ (root a) > 0`.
2. **The decomposition.** Enumerate the positive roots of `θ` as `l_M ++ l_N`.
   Here `l_M` lists the roots with `θ₀ = 0` and `τ > 0`, and `l_N` is
   `bandList R θ₀ 1 M`, which lists the roots of positive `θ₀`-degree by
   decreasing degree. The Iwasawa decomposition gives
   `g = t · u_M · u_N · c` with `t` a torus point and `c` in the stabilizer of
   the bounds at the origin.
3. **The centralizing part.** Set `h = t · u_M`. The roots in `l_M` vanish on
   `H` (they have `θ₀ = 0`), so `u_M` fixes `z`
   (`RootElements.prod_adjoint_toral`), and so does `t`. Moreover
   `h⁻¹ g = u_N · c`, so it remains to show that `u_N` stabilizes the bounds.
4. **The vector `Y`.** Torus points fix `x` and `c` preserves integrality, so
   `Ad(u_N⁻¹) Y` is integral for `Y = Ad(u_M⁻¹) x`. `Y` has `θ₀`-degree zero
   because `x` does and `u_M` preserves degrees. Since
   `Ad(u_N⁻¹) Y - Y` lies in degrees `≥ 1`, `Y` is integral
   (`Chart.splitBound_of_deg_zero`).
5. **Determinants.** For `j > 0`, the bracket matrix of `Y` in degree `j` has
   determinant `∏ (H + H') (root b)` over the roots of degree `j`
   (`Chart.det_bracketMatrix_adjoint`). For such `b`, `θ₀ (root b) ≠ 0`, so
   `H (root b)` has valuation zero and `H' (root b)` has positive valuation.
   Hence each factor, and so the determinant, has valuation zero.
6. **Conclusion.** If the expansion degree of the root elements is `0`, every
   root element lies in the stabilizer
   (`RootElements.elem_mem_of_degree_zero`). Otherwise
   `RootElements.integral_of_band` makes every parameter of `u_N` integral, and
   `RootElements.elem_mem` applies. In both cases `u_N` is a product of
   elements of the stabilizer.

## Consequence

`leadingAbsolute_of_originIwasawa` shows that `OriginIwasawaStatement` implies
`LeadingAbsoluteStatement`. For a chart produced by Weyl words, the Iwasawa
statement supplies root elements, `Chart.originCore_of_iwasawa` gives
`Chart.OriginCore`, and `Chart.leadingAbsolute_of_originCore` finishes.

The proof translates to the origin and uses the Iwasawa decomposition
adapted to the Levi subgroup of the leading term. Projection to degree zero
shows that `Y` is integral. The bracket with `Y` is invertible over the
valuation ring on each positive graded piece, so the proof recovers integral
unipotent coordinates degree by degree.
