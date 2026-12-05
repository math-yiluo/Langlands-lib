# Equivariance of the base change of vanishing cycles of two strict charts

The setting is that of `Langlands.Correspondence.Laumon.ChartBaseChangeStalks`.
`chartBaseChangeTransformMap` compares the stalk complexes of vanishing cycles
at a geometric point `x₀` of the strict special fibre of a chart and at a point
`x₁` over it on the changed chart. Each stalk complex carries the action
`pointStalkAction` of an element `σ` of `Gal(endGenericClosure k/endField k)`
that fixes the chart, at a point moved by `τ`. This file shows that the
comparison intertwines these actions as soon as the base change of vanishing
cycles intertwines the actions of `σ` on the complexes of vanishing cycles.

Three general lemmas come first.

- `map_homEquiv_comp_map_eq`: for an adjunction `F ⊣ G`, an endofunctor `T`
  and `ε : F ⟶ F ⋙ T`, the adjoint of `ε ≫ T(counit) ≫ tr` for a map
  `tr : T M ⟶ M` is natural in `(M, tr)`. A map `φ : M ⟶ M'` with
  `tr ≫ φ = T(φ) ≫ tr'` intertwines the adjoints, also after a functor `Γ`.
  The proof uses the naturality of `homEquiv`, of `ε` and of the counit.
- `transport_comp_eq_map_comp_transport_aux` is an abstract pasting lemma for
  the transport of an action along a change of point. Its functors stand for
  derived pullbacks and its isomorphisms for the composition isomorphisms of
  derived pullbacks. Associativity constraints for these isomorphisms are
  hypotheses.
- `transport_comp_eq_map_comp_transport` is its instance for derived
  pullbacks. Let `t : Pt ⟶ Pt` move points `x₀ : Pt ⟶ S₀`, `x₁ : Pt ⟶ S₁`
  with `x₁ ≫ b = x₀`, compatibly with endomorphisms `s₀`, `s₁` such that
  `s₁ ≫ b = b ≫ s₀ = c`. Suppose `β ≫ m : L(b)^* M₀ ⟶ M₁` intertwines actions
  `a₀ : L(s₀)^* M₀ ⟶ M₀` and `a₁ : L(s₁)^* M₁ ⟶ M₁`, up to the
  identifications of `L(c)^* M₀`. Then the induced map of the pullbacks to
  `Pt` intertwines the transported actions. The associativity constraints
  are instances of `leftDerivedUpperStarCompOfEq_hom_app_assoc` and
  `leftDerivedUpperStarCompOfEq_hom_app_eq`.

`pointStalkAction_comp_pointComplexMap_of_transport`: a map `γ` between the pullbacks to a
point of complexes on the strict special fibres of two charts intertwines
the stalk actions `pointStalkAction` as soon as it intertwines the
transported actions on the pullbacks. `pointStalkAction` is the adjoint, for
the adjunction `derivedUpperStarLowerStarAdjunction` along the structure map
to `Spec ℤ`, of such a transported action. The statement is therefore an
instance of `map_homEquiv_comp_map_eq`.

`pointStalkAction_comp_chartBaseChangeTransformMap` is the main result. Let
`t` be a base change of the vanishing-cycles triangle of `B` and `S₀`, `S₁`
families of maps and actions of vanishing cycles on the two charts. Let
`e : B|_{X₁} ⟶ B₁` be a map of inputs and `x₁` a point over `x₀`, both moved
by `τ` under `σ`. Suppose the third component of `t`, followed by the map
of vanishing cycles of `e`, intertwines the actions of `σ` on vanishing
cycles, up to the identifications of `L(c)^*` for
`c = s₁ ≫ b = b ≫ s₀`. Then `chartBaseChangeTransformMap` intertwines the
stalk actions of `σ` at `x₀` and `x₁`. The proof unfolds the comparison,
applies `pointStalkAction_comp_pointComplexMap_of_transport` and then
`transport_comp_eq_map_comp_transport`.
