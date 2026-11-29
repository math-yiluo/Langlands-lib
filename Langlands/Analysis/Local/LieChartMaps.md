# The Lie orbit map and its chart near a point of the centralizer

The module `Langlands.Analysis.Local.LieChartMaps` sets up the Lie algebra analogue of the orbit
map of `Langlands.Analysis.Local.WeylChartMaps`. Here `F` is a nontrivially normed field, `R` a
normed `F`-algebra and `γ` a unit of `R`; `T = torusGroup γ` is the centralizer of `γ` in `Rˣ`
and `C = centralizerAlg F γ` its centralizer subalgebra. Coordinates `x = (v, s)` lie in
`Coord F γ`: `v` in the image of the adjoint defect `defect F γ` (the transverse space) and `s`
in `C`.

## Definitions

- `lieOrbitMap hcomm`: for commutative `C` (hypothesis `hcomm`), the map
  `LeftQuotient T × C → R`, `(T g, y) ↦ g⁻¹ y g`. It is well defined because every element of
  `T` lies in `C` and so commutes with `y`. `lieOrbitMap_mk` computes it on a coset `T g`.
- `lieChart γ y₀ x = (1 + v)(y₀ + s)(1 + v)⁻¹`, with the ring inverse; `lieChart_zero`:
  `lieChart γ y₀ 0 = y₀`.
- `transverseAd hy₀`: for `y₀ ∈ C`, the commutator `v ↦ v y₀ − y₀ v` as an `F`-linear
  endomorphism of the transverse space. It is well defined by `commutator_mem_range_defect`:
  if `v = γ w γ⁻¹ − w`, then `v y₀ − y₀ v` is the defect of `w y₀ − y₀ w`, since `y₀` commutes
  with `γ` and `γ⁻¹`.
- `IsTransverselyRegular hy₀`: `transverseAd hy₀` is bijective.
- `lieDerivative hγ hy₀ hreg`: for `γ` in regular position and `y₀` transversally regular, the
  continuous linear equivalence `Coord F γ ≃L[F] R` obtained by composing
  `transverseAd hy₀ × id` with `coordCLE hγ`; `lieDerivative_apply` gives
  `lieDerivative x = s + v y₀ − y₀ v`.

## Results

- `lieOrbitMap_rightTranslate`: right translation of the coset by `g` conjugates the value,
  `lieOrbitMap (T x g, y) = g⁻¹ · lieOrbitMap (T x, y) · g`.
- `hasStrictFDerivAt_lieChart`: for complete, finite-dimensional `R` over a complete field, the
  strict derivative of `lieChart γ y₀` at `0` is `lieDerivative`. This follows from the product
  rule and the derivative `−id` of the ring inverse at `1`
  (`hasStrictFDerivAt_ringInverse`): the derivative of
  `(1 + v)(y₀ + s)(1 + v)⁻¹` at `0` is `v y₀ + s − y₀ v`.

## Role

The map `transverseAd hy₀` is the restriction of `− ad y₀` to the transverse space. When `γ`
is in regular position the transverse space is an `ad y₀`-stable complement of `C`, so the
absolute value of the determinant of `transverseAd hy₀` is `|det(ad y₀)_{R/C}|`; for a Cartan
subalgebra `C` this is Harish-Chandra's `|η(y₀)|`, with `η(Y) = det(ad Y)_{g/h}`. The chart
linearizes the map `(g, H) ↦ g⁻¹ H g` from (cosets of the torus) × (Cartan subalgebra) to the
Lie algebra, whose
Jacobian `|η|` is the weight in Weyl's integration formula on the Lie algebra (Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, with notes by S. DeBacker and
P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, §1.3, Lemma 1.8, printed p. 8).
The construction here is an internal derivation in additive coordinates, parallel to the
group chart `conjChart` of `Langlands.Analysis.Local.WeylChartMaps`.
