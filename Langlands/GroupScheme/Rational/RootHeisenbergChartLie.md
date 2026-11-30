# The Lie algebra of a multipliable root group in chart coordinates

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergChartLie`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `N` be a Heisenberg normal form of the root group `U` of a multipliable relative root over a
field `k`, with doubled root group `U₂` and quotient map `q : U → V = U/U₂`. Let `e`, `e'` be
natural vector coordinates on `V` and `U₂` in which the cocycle is bilinear. The module
identifies the Lie algebra of `U` with `kᵈ × kᵐ` through the first-order chart coordinates
`(lieVec, lieCenter)` (module `RootHeisenbergChartRational`). It also records the chart
coordinates of points and tangent vectors coming from `U₂`. These are the coordinate forms of
`Lie(U_a) = 𝔤_a ⊕ 𝔤_{2a}` with `Lie(U_{2a}) = 𝔤_{2a}` (Borel–Tits, *Groupes réductifs* (1965),
§3). The formulation is internal to the Library.

## Points

- `chartEquiv_zero_vec`: the chart point with coordinates `(0, w)` is `incl(w)`.
- `chartEquiv_comp_q`: composing a chart point with `q` reads off its vector coordinate.
- `ratVec_mul`: the vector chart coordinates of rational points are additive.
- `ratVec_eq_zero_iff`: a rational point has vanishing vector chart coordinates iff its image in
  `V` is trivial.
- `ratVecU₂ w`: the coordinates `e'(w)` of a rational point `w` of `U₂`, read in `k`.
  `ratVec_inclusion` and `ratCenter_inclusion`: `incl(w)` has chart coordinates `(0, ratVecU₂ w)`.

## Tangent vectors

- `liePoint v c`: the point of `U` over `k[ε]` with chart coordinates `(ε v, ε c)`.
  `ΓSpecIso_hom_fstHom_appTop` and `reduction_liePoint`: it reduces to the identity modulo `ε`.
- `lieOf R' v c : GenericLie R' U`: the tangent vector with chart coordinates `(ε v, ε c)`.
  `lieVec_lieOf` and `lieCenter_lieOf` say that its first-order chart coordinates are `v` and `c`.
- `fst_chartEquiv_symm_vec`, `fst_chartEquiv_symm_center`: the chart coordinates of a point over
  `k[ε]` reducing to the identity have no constant term.
- `lie_ext`: tangent vectors are determined by their first-order chart coordinates.
- `dualNumber_mul_eq_zero`: products of dual numbers without constant term vanish.
  `dualRead A`: the global sections of `Spec A[ε]` read in `A[ε]`, as a ring homomorphism.
- `snd_chartEquiv_symm_vec_mul`, `snd_chartEquiv_symm_center_mul`: the first-order chart
  coordinates of a product of points over `k[ε]` are the sums of those of the factors. For the
  central coordinate this uses that the cocycle of two points without constant term vanishes.
- `lieVec_add`, `lieCenter_add`, `lieOf_add`: the first-order chart coordinates, and `lieOf`, are
  additive.
- `lieOf_lieVec_lieCenter`: every tangent vector is `lieOf` of its first-order chart coordinates.
- `lieVec_map_inclusion`, `lieCenter_map_inclusion`: the differential of `incl : U₂ → U` has
  vanishing vector chart coordinates, and its central chart coordinates are the vector Lie
  coordinates of the tangent vector of `U₂` in the coordinates `e'` (`vectorLieCoordinates`).
