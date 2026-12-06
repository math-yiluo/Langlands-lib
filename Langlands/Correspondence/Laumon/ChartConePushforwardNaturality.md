# Naturality of the pushforward exchange of vanishing cycles on strict charts

Let `v : X₁ ⟶ X₂` be a morphism of strict charts over `Spec A`, with total-space
map `c` and special-fibre map `cₛ`. The vanishing cycles of a chart are the
third vertices of the chosen vanishing-cycles triangles. Their maps are those
transported from the functorial specialization cone `chartSpecializationCone`
by `FunctorialCone.transportMap`.

`chosenChartPushforwardExchange_naturality` states that the third vertices of
`chosenChartPushforwardExchange` are natural for these transported maps. For a
morphism `g : K ⟶ K'` on the source chart, the square formed by the transported
map of `Rc_* g` on the target chart, the exchanges at `K` and `K'`, and
`Rcₛ_*` of the transported map of `g` commutes.

Two general lemmas prove this:

- `triangle_naturality_hom₃`: the third vertex of a natural transformation of
  triangle-valued functors is natural. Applied to
  `strictChartConePushforwardExchange`, it gives the naturality square on the
  cone triangles.
- `conj_naturality`: a natural square stays commutative after conjugating its
  four corners by isomorphisms, when both horizontal maps are given as
  conjugates of the original ones.

The conjugating isomorphisms are the comparisons `FunctorialCone.thirdIso`
between the chosen triangles and the cone triangles. The formula
`chosenChartPushforwardExchange_hom₃` shows that the chosen exchange has the
required conjugate form.
