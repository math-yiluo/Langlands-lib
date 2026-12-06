# Composition law of the pullback exchanges of cone triangles

Take morphisms of specialization squares `h` from `(T₁, S₁, G₁)` to
`(T₀, S₀, G₀)` and `k` from `(T₂, S₂, G₂)` to `(T₁, S₁, G₁)`, and a third
morphism `l` whose components are the composites, `kT ≫ hT = lT` and so on.
`chartPullbackConeExchange_comp_hom₃` states that, on the third vertex, the
exchange `chartPullbackConeExchange` along `l` equals the exchange along `h`
followed by the exchange along `k`. The two sides are compared through the
composition isomorphisms `leftDerivedUpperStarCompOfEq` of the derived
pullbacks on the total spaces and on the special fibres.

The proof substitutes the composites and applies the general composition law
`derivedConeTriangleExchangeWithUnit_comp_hom₃` for derived cone exchanges
built with computation units. Its hypotheses are three pasting identities:

- `upperStarSquareComparison_paste_vert₂` for the special-fibre pullback
  comparisons;
- `upperStarSquareComparison_paste` for the generic-fibre comparisons;
- `unitExchangeSnd_paste_along` for the mates of the generic comparisons.

The computation units of the derived pullbacks are related by
`leftDerivedUpperStarComp_hom_app_Q`. No étaleness assumption is used, because
every exchange is computed on complexes through the computation units.
