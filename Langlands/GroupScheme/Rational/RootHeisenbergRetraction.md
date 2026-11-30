# Retractions of a multipliable root group onto its doubled root group

Module `Langlands.GroupScheme.Rational.RootHeisenbergRetraction`. All declarations are at an
arbitrary universe `u`.

## Setting

`k` is a field, `S` a commutative group scheme and `G` a group scheme over `k` (in the
applications `S` is a split torus of `G`), `a` a character of `S`, `j : U → G` and
`j₂ : U₂ → G` representatives of the root subgroups `U_a` and `U_{2a}`, `C` a doubled-root
commutator pairing with quotient `q : U → V` (`DoubleRootCommutatorPairing`), and
`N : HeisenbergNormalForm C` a Heisenberg normal form: an inclusion `incl : U₂ → U` onto the
kernel of `q` and a section `sec : V → U` of schemes. `e` and `e'` are vector coordinates on
`V` and `U₂` over every test scheme (`IsNaturalVectorCoordinates`). By the Library's
`HeisenbergNormalForm.exists_testChartPoint_eq` and `testChartPoint_injective`, every point of
`U` over a test scheme `T` is uniquely a chart point `incl(w) · sec(x)` with coordinate vectors
`w`, `x` over `Γ(T, 𝒪)`.

## Statements

In namespace `Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`, for coefficients
`c : Fin d → Fin d → Fin m → k` of a quadratic map `Q(x)_l = ∑ₛ ∑ₜ xₛ xₜ c(s, t, l)`
(`quadMap c T`, the map `UnitaryChartUpgrade.quad` over `Γ(T, 𝒪)`):

- `doublePart N g`, `doublePart_spec`, `doublePart_eq`, `doublePart_comp`: the doubled-root part
  `w` of a point `g = incl(w) · sec(q g)`, its uniqueness and its naturality in the test scheme.
- `retractionPoint N e e' c g`: the point of `U₂` with coordinates `e'(w) + Q(e(q g))`.
- `retraction N e e' c : U.X ⟶ U₂.X`: the morphism of schemes given by `retractionPoint` on the
  universal point `𝟙 U.X`. It is a morphism of the underlying schemes; no compatibility with
  the group laws is stated.
- `comp_retraction` (for natural vector coordinates, `he`, `he'`): for every test point `g`,
  `g ≫ retraction = retractionPoint g`.
- `doublePart_testChartPoint`, `testChartPoint_zero`: the doubled-root part of the chart point
  `incl(w) · sec(x)` is the point of `U₂` with coordinates `w`, and the chart point with
  coordinates `(w, 0)` is `incl` of the point of `U₂` with coordinates `w`.
- `testChartPoint_comp_retraction` (with `he`, `he'`): the retraction sends the chart point
  with coordinates `(w, x)` to the point of `U₂` with coordinates `w + Q(x)`.
- `inclusion_comp_retraction` (with `he`, `he'`): `incl ≫ retraction = 𝟙` on the underlying
  scheme of `U₂`, that is, the retraction is a retraction of the inclusion `U₂ → U`.
- `chartPoint_comp_retraction_comp_inclusion` and `chartPoint_comp_retraction_comp_inclusion'`:
  (with `he`, `he'`) on rational chart points with `k`-valued coordinates
  (`HeisenbergNormalForm.chartPoint`), the retraction followed by the inclusion sends `incl(w) · sec(x)` to `incl(w + Q(x))`, written
  as the chart point with quotient coordinate `0`, respectively through
  `rationalVectorCoordinates e'` without the quotient coordinate.

In namespace `Langlands.GroupScheme.RelativeRoot`:

- `UnitaryChartData k U d m E L`: for a finite extension `E/k` and a separable quadratic
  extension `L/E`, the data of `k`-linear maps `A : L → k^d`, `B : L → k^m`, a `k`-bilinear map
  `H : L × L → k^m` with `A` bijective, and a homomorphism `ψ : R_{E/k} U_{L/E} → U`.
- `UnitaryChartData.IsChart D N e e'`: `ψ` sends the rational point of every parameter
  `(u, v)` to the chart point `incl(B v + H(u, u)) · sec(A u)` of `N`. Maps `A`, `B`, `H` of this
  form for a rational chart are produced by the Library's
  `HeisenbergNormalForm.exists_unitaryChartForm`.

## Mathematical origin

For a multipliable root `a`, the root group `U_a` is an extension of the vector group
`U_a / U_{2a}` by the vector group `U_{2a}`. The section of the Heisenberg normal form gives a
decomposition of the underlying scheme of `U_a` as a product `U_{2a} × U_a / U_{2a}`. The
projection to the first factor, corrected by a quadratic polynomial in the quotient coordinates,
is the retraction of this module. This is an internal construction of the Library and is not
taken from a source. The correction is chosen in the module `MultipliableRootBlockDouble` so that
the retraction is compatible with the unitary lattice charts of Kaletha–Prasad, *Bruhat–Tits
theory: a new approach* (2023), §C.4, literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.

## Proof

- `retraction` is defined on the universal point `𝟙 U.X`. `comp_retraction` follows from the
  naturality of the decomposition (`doublePart_comp`), of the vector coordinates (`he`, `he'`),
  and of the quadratic map along `k`-algebra maps (`UnitaryChartUpgrade.quad_map`, applied to
  the map of relative global sections `(algΓ k).map g`).
- `testChartPoint_comp_retraction` combines `comp_retraction`, `doublePart_testChartPoint` and
  `testChartPoint_comp_q`.
- `inclusion_comp_retraction`: the inclusion is the chart point `incl(w) · sec(0)` with `w` the
  coordinates of the universal point of `U₂` (`testChartPoint_zero`, using `one_sec`), and
  `Q(0) = 0`.
- The rational forms read the chart point over the identity test scheme
  (`chartPoint_eq_testChartPoint`), and use `quad_map` along `Γ(Spec k, 𝒪) ≅ k`.
