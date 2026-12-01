# The punctured end traits map to the generic point of the line

Module `Langlands.Correspondence.Laumon.PuncturedEndGenericPoint`, namespace
`Langlands.Henniart.Laumon`. Let `k` be a field and `e` one of the four ends `0`, `∞`, `0'`,
`∞'` (`FourierEnd`). The module `Langlands.Correspondence.Laumon.Traits` defines the punctured
henselian trait `puncturedEnd k e = Spec (endField k)`, where `endField k` is the separable
closure of `k(t)` in `k((t))`, and its map `puncturedEndToLine k e` to the affine line
`affineLine k`. That map is `Spec` of the ring map `k[x] → endField k` that is the constants on `k`
and sends the coordinate `x` to `endLineCoordinate k e = t ^ ε`. Here `t` is the uniformizer
`endUniformizer k e`, the image of the variable of `k(t)`, and `ε = e.coordinateExponent` is
`1` at `0, 0'` and `-1` at `∞, ∞'`. The `Spec` map is followed by the isomorphism
`affineLine.isoSpecPolynomial k`.

The module proves that every point of the punctured trait maps to the generic point of the line.
This follows from the module's result that the coordinate map `k[x] → endField k` is injective.
The coordinates at the ends follow Laumon 1987. In (1.4.1), p. 148, `y = 1/x` is the coordinate
of `D - {0}` near `∞`. In (2.4.2.1)(ii)–(iii), p. 162, the uniformizer `π` of the trait at `∞` is
sent to `1/x`. So at `∞` the coordinate `x` of `A` pulls back to `t⁻¹`, where `t` is the
uniformizer.

## Results

- `eval₂_endUniformizer_injective k e`: the ring map `k[x] → endField k`, `x ↦ t`, is injective.
  It equals the composite `k[x] → k(t) → endField k` (checked on constants and on `x` with
  `Polynomial.ringHom_ext`). The first map is injective because `k(t)` is the fraction field of
  `k[x]` (`IsFractionRing.injective`), and the second is a ring map out of a field.
- `eval₂_endLineCoordinate_injective k e`: the ring map `k[x] → endField k`, `x ↦ t ^ ε`, is
  injective. The case `ε = 1` is the previous result. For `ε = -1`, let `p` be a polynomial with
  `p(t⁻¹) = 0`. Then `t ≠ 0`: otherwise `x ↦ t` would send the nonzero polynomial `x` to `0`.
  Mathlib's `Polynomial.eval₂_reverse_eq_zero_iff` shows that the reverse of `p` vanishes at
  `(t⁻¹)⁻¹ = t`. So the reverse of `p` is zero by the previous result, and hence `p = 0`
  (`Polynomial.reverse_eq_zero`).
- `puncturedEndToLine_base k e p`: for every point `p` of `puncturedEnd k e`,
  `(puncturedEndToLine k e).base p = genericPoint (affineLine k)`. The `Spec` of an injective ring
  map from a domain to a field sends the unique point to the generic point; this is the
  weil-conjectures lemma `AlgebraicGeometry.SpecMap_apply_eq_genericPoint`, applied with the
  injectivity above. An isomorphism, being an open immersion, sends the generic point to the
  generic point (Mathlib's `genericPoint_eq_of_isOpenImmersion`).

## Dependencies

The module imports `Langlands.Correspondence.Laumon.Traits` for the definitions and
`WeilConjectures.AlgebraicGeometry.Curve.GenericModelSpread` (weil-conjectures, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`) for `AlgebraicGeometry.SpecMap_apply_eq_genericPoint`.
