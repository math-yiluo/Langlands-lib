# Adapted chart data from lattice subgroups

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelExistence`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `N` be a Heisenberg normal form of the root group `U` of a multipliable relative root `a`
over a field `k`. Let `e`, `e'` be natural vector coordinates on `V = U/U₂` and `U₂` in which the
cocycle is bilinear, and let `A` be a domain with fraction field `K ⊇ k`. The main result,
`exists_adaptedChart_of_subgroup`, gives sufficient conditions for a subgroup of `U(K)` to be
the group of integral points of the model of some adapted chart data (module
`RootHeisenbergAdaptedModel`). The module also
proves the chart facts used to verify its hypotheses for the integral points of a root group
model: points with vanishing vector coordinate come from `U₂`; vector chart coordinates are
regular functions; the split torus acts on chart coordinates by `a` and `2a`.

The scaling by the torus is the weight decomposition `Lie(U_a) = 𝔤_a ⊕ 𝔤_{2a}` of Borel–Tits,
*Groupes réductifs* (1965), §3, in coordinates. The lattice description generalizes that of the
models of the unitary group in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Lemma C.4.2 and Corollary C.4.3 (pp. 700–701), in the coordinates (C.4.1)–(C.4.2). The
formulation is internal to the Library.

## Chart coordinates over `K`

- `ratChartEquiv he he' hb K`: the chart coordinates of `U_K(K)`, read in `K`, as an isomorphism
  with the vector bilinear coordinate group whose coefficients are the chart coefficients pushed
  to `K` (`vec_ratChartEquiv`, `center_ratChartEquiv`).
- `exists_eq_map_inclusion_of_chartVec_eq_zero`: a point `g` of `U_K(K)` with `chartVec g = 0` is
  the image of a point `w` of `U₂(K)`, and `chartCenter g` is the coordinate vector of `w` in the
  coordinates `e'` extended to `K` (`rationalCoordinateVector`, `vectorBaseChangeCoordinates`).
- `exists_chartVec_eq_evaluation`: for every index `l` there is a regular function `f` on `U_K`
  with `chartVec g l = f(g)` for all `g ∈ U_K(K)`. The function `f` is the `l`-th vector chart
  coordinate of the universal point, the identity of `U_K`. The claim follows from naturality of
  the chart coordinates (`basePointsEquiv_naturality`).

## The torus action

Assume `e` and `e'` are weight coordinates (`IsWeightVectorCoordinates`) for the actions of the
split torus `S` on `V` with weight `a` and on `U₂` with weight `2a`.

- `gm_pointsEquiv_two_nsmul`: the value of `2a` at a test point of `S` is the square of the value
  of `a`.
- `act_chartEquiv`: conjugation `g ↦ s g s⁻¹` by a test point `s` of `S` sends the chart point
  `(x, w)` to `(a(s) x, a(s)² w)`, by `act_inclusion` and `act_sec`.
- `chart_act_baseChangeCoeff`: for a `K`-point `s` of `S`, conjugation scales the chart
  coordinates of `U_K(K)` by `a(s)` and `a(s)²` (`Lie.characterValue`).
- `ratVec_act`: for a rational point `s` of `S`, conjugation scales the vector chart coordinates
  of `U(k)` by `a(s)` (`rationalCharacterEval`).

## Existence

`exists_adaptedChart_of_subgroup R BV BW hV hV' hW hscale hsum hunit`. Let `R` be a subgroup of
`U_K(K)` and `B_V`, `B_W` invertible matrices over `K`, with the hypotheses:

- `hV`, `hV'`: the vector chart coordinates of the points of `R` are exactly the vectors
  `B_V a`, `a ∈ Aᵈ`;
- `hW`: a point with vanishing vector chart coordinate lies in `R` iff its central chart
  coordinate is `B_W b` with `b ∈ Aᵐ`;
- `hscale`: `R` is stable under the scalings `(x, w) ↦ (u x, u² w)` of chart coordinates by units
  `u` of `A`;
- `hsum`, `hunit`: every element of `A` is a sum of two units, and some unit `u` has `1 - u` a unit.

Then `R = (D.model he he' hb).integralPoints` for some adapted chart data `D` over `A`.

Proof. Transport `R` along `ratChartEquiv` to a subgroup of the vector bilinear coordinate group
over `K`, and apply `VectorBilinearCoordinate.exists_quadMap_of_subgroup` (module
`VectorBilinearCoordinateNormalForm`). This gives `q` and the integral coefficients. Then compare
with `AdaptedChart.mem_integralPoints_iff` (module `RootHeisenbergAdaptedModelPoints`).
