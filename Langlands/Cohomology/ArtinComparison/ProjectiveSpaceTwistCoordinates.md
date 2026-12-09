# Holomorphic sections of the twists of relative projective space

Let `Y` be a scheme over `Spec ℂ`, `π : ℙⁿ_Y ⟶ Y` the projection and `V` an open set of `Y(ℂ)`.
This module proves that every holomorphic section of the analytified twist `𝒪(D)ᵃⁿ` over
`π⁻¹(V) ⊆ ℙⁿ_Y(ℂ)` is uniquely of the form `∑_α a_α X^α`, with holomorphic functions `a_α` on `V`
and `α` running over the exponents of the monomials of degree `D`. This computes the analytic side
of the degree-zero comparison for the twists: Serre, *Géométrie algébrique et géométrie
analytique*, n° 13, Lemme 5, in the absolute case, and SGA 1, Exposé XII, Théorème 4.2, in the
relative case. Those sources reach the twists from the structure sheaf by a hyperplane induction;
the proof here is direct, by the fibrewise growth argument of `ProjectiveSpaceFibreGrowth` (see
the section "Relation to the literature" there). All declarations live in the namespace
`Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Covers and vanishing

- `iSup_chartOpen`: the standard opens `D₊(X i)` cover the integral model `ℙⁿ_ℤ`.
  `exists_mem_chartOpenOver`: every complex point of `ℙⁿ_Y` lies over one of them.
- `sheafOfModules_eq_zero_of_cover`: a section of a sheaf of modules whose restrictions to the
  members of an open cover vanish is zero.

## The twist, its analytification and the chart coordinates

- `twistX n D Y` is the inverse image along `toIntegral Y : ℙⁿ_Y ⟶ ℙⁿ_ℤ` of the twisting sheaf
  `integralTwist n D` (module `ProjectiveSpaceTwistFrames`), and `twistAn n D Y` its
  analytification (`complexModuleAnalytification`).
- `chartOpenAn n Y i` is the set of complex points of the chart `D₊(X i)`, and `anFrame n D Y i`
  the holomorphic frame `X i ^ D` of `twistAn` over it: the analytification
  (`LocalFrame.analyticFrame`) of the inverse image of `chartFrame n D i`.
- `chartCoordAn i s` is the coordinate of a holomorphic section `s` over `W` in this frame, a
  holomorphic function on `W ∩ D₊(X i)`, and `coordFun i s` is this function extended by zero to
  all complex points (`extendSection`). `coordFun_eq_repr` computes it on any smaller open
  (`LocalFrame.frameBasis_repr_restrict`).
- `coordFun_add`, `coordFun_zero`, `coordFun_sub`, `coordFun_smul`, `coordFun_sum_smul` (with
  `chartCoordAn_add`, `chartCoordAn_smul` and the additive map `coordFunAddHom`) state that the
  coordinate is additive and `𝒪ᵃⁿ`-linear.
- `eq_zero_of_coordFun`: a holomorphic section whose chart coordinates all vanish is zero
  (`sheafOfModules_eq_zero_of_cover` for the cover by the charts).

## Monomial sections

- `monomialX n D Y α` is the inverse image on `ℙⁿ_Y` of the global monomial section `X^α`, and
  `monomialAn n D Y α` its image under the unit of the analytification adjunction, a holomorphic
  section over all complex points (`topAn n Y`, `le_topAn`). `monomialOn n D Y α W` is its
  restriction to `W`; `monomialX_restrict` and `monomialAn_restrict` describe restrictions to the
  charts.
- `chartCoordAn_monomialOn`: the chart coordinate of `X^α` in the frame `X i ^ D` is the
  analytification of the chart function `X^α / X i ^ D`. The proof combines
  `LocalFrame.unit_frameBasis_repr` with `pullback_chartFrame_repr_monomial`.
- `coordFun_monomialOn_chartPoint`: at a chart point `[w]` with `w i ≠ 0`, this coordinate is
  `w^α / w i ^ D` (`complexLocalValue_chartPoint`, `chartEval_mk_mul`).
- `frameBasis_anFrame`: on an open inside `D₊(X k)`, the frame `X k ^ D` is the monomial section
  `X k ^ D` (`pullback_monomialSection_diag`, `LocalFrame.unit_frameBasis`).

## Transition functions

- `coordFun_transition`: on the overlap of the charts of `X i` and `X k`, the coordinate in the
  frame `X i ^ D` is the coordinate in the frame `X k ^ D` times the coordinate of `X k ^ D` in the
  frame `X i ^ D` (expand `s` in the frame `X k ^ D`, which is the monomial section by
  `frameBasis_anFrame`, and use linearity of the coordinate).
- `coordFun_chartPoint_transition`: at a chart point `[w]` with `w 0 ≠ 0`, `w k ≠ 0`, the
  coordinates satisfy `coordFun 0 s [w] = coordFun k s [w] · (w k / w 0) ^ D`, by
  `coordFun_transition` and `coordFun_monomialOn_chartPoint`. These are the hypotheses of the
  fibrewise argument of `ProjectiveSpaceFibreGrowth`.

## Combinations of monomials

- `preimageAn n Y V` is the set of complex points of `ℙⁿ_Y` lying over `V`;
  `chartPoint_mem_preimageAn`: a chart point over `y` lies in it if and only if `y ∈ V`.
- `monomialCombination n D Y V a` is the holomorphic section `∑_α π^*(a_α) · X^α` over
  `preimageAn n Y V`, for holomorphic functions `a_α` on `V`.
- `coordFun_monomialCombination_fibrePoint`: on the fibre point with affine coordinates `z` in the
  chart of `X 0` over `y ∈ V`, its coordinate is `∑_α a_α(y) · w^α` with `w = (1, z)`.
- `eq_zero_of_monomialCombination_eq_zero`: if `∑_α a_α X^α = 0` then all `a_α = 0`. At each
  `y ∈ V` the previous formula gives `∑_α a_α(y) w^α = 0` for all `w = (1, z)`, and
  `eq_zero_of_sum_fibreExponent` applies.
- `exists_eq_monomialCombination`: every holomorphic section `s` over `preimageAn n Y V` is
  `monomialCombination n D Y V a` for some `a`. Each chart coordinate `coordFun k s` is complex
  analytic as a germ on the ambient space `ℙⁿ_Y(ℂ)` at every fibre point of the chart of `X k`
  over `V` (`isComplexAnalyticAt_extendSection`, since these points lie in the open chart within
  the preimage of `V`), and the coordinates satisfy the transition relation
  (`coordFun_chartPoint_transition`), so `exists_fibreCoefficients`
  gives holomorphic `a_α` on `V` with `coordFun 0 s = ∑_α a_α w^α` on the fibre points of the
  chart of `X 0`. The section `s − ∑_α a_α X^α` then has vanishing coordinate in the chart of
  `X 0` over `V`. By `fibre_eq_zero` all its chart coordinates vanish (every point of a chart is a
  fibre point, `exists_eq_fibrePoint`), so it is zero by `eq_zero_of_coordFun`.
