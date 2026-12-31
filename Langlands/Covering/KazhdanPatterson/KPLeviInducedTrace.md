# Fixed vectors of an induced Hilbert realization

Fix a trace cover of rank `r+1` and a finite set `V` of finite places satisfying
`C.IsUniformOutside V`. Every finite place outside `V` is then tame and has
the required uniform levels. For this choice of `V`,
`AdelicUnitaryAction.HasDenseSections` asks for a dense equivariant realization
of sections with coefficients in a single `LeviSectionFamily`. The section
representation is smooth on the finite adelic cover, and evaluation satisfies
the normalized parabolic covariance law at every finite place outside `V`.
This is a hypothesis on the realization. It does not assert the existence of
such a model for a particular spectral summand.

The scalar and trace results assume a complete complex Hilbert space, Mezo's
Assumption 1 for `n`, `r+1` and `c`, and `1 < r+1`. The arithmetic, rank
and outside-level hypotheses allow the family's `localAction` to supply
the scalar law at each outside place.

`HasDenseSections.project` computes all standard Hecke operators and their
adjoints on the outside projection. First take a realized section. Smoothness
gives a finite orbit under `outsideLift V` by `finite_orbit_outsideLift`, so
`KPSectionRealization.project` realizes the projection by an algebraic orbit
mean. Each tame lift acts trivially on that mean. Thus `fixedSection` gives
the correct local sections on all centralizer translates. Applying
`uniformLetters_realize` from `KPLeviAdelicTrace` gives the scalar identity.
Both sides are continuous in the original Hilbert vector, so density gives
the result on the whole space. In particular `HasDenseSections.fixed` gives
the simultaneous action on every vector fixed by the outside subgroup.

For an operator `A` with fixed image and a bounded `B`, the word in
`kpIntertwinedWordTrace` acts between `A` and `B`. When the composite is
trace class, `HasDenseSections.intertwined` evaluates this trace by
`kpIntertwinedWordTrace_eq`. When `A` itself is trace class and the inducing
family comes from a proper genuine discrete Levi summand, the final result
`HasDenseSections.leviTerm` additionally assumes compactness of `AdeleQuotient K`
and, at each finite place, a bicontinuous ring isomorphism from `FiniteCompletion`
to the completion for the adic absolute value. These are inputs to the
parameter factorization. Cyclicity moves `B` to the input of `A`. The resulting
operator has image in the range of `A`, on which the common parameter factors
by `IsDiscreteProper.leviParameter`. Applying `KPLeviTraceTerm.of_heckeGenerators`
gives a proper Levi trace term without a commutation assumption on `B`.
