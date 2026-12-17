# Gluing morphisms along an elementary distinguished square

Internal infrastructure for the proof of
`Langlands.GroupScheme.FppfTorsor.EtaleExcisionStatement`. The module gives morphisms out of
schemes a gluing property along a Nisnevich square formed by an open
immersion `u : U ⟶ S` and an étale `d : D ⟶ S` that is an isomorphism over a closed complement
of `U`. It depends only on Mathlib. The declarations are in the namespace
`Langlands.AlgebraicGeometry.NisnevichSquare`.

## Two-member fppf coverings

`g₁ : A₁ ⟶ X` and `g₂ : A₂ ⟶ X` are flat morphisms, locally of finite presentation, and
jointly surjective (`∀ x, x ∈ Set.range g₁ ∨ x ∈ Set.range g₂`).

- `pairArrows g₁ g₂` is the family indexed by `WalkingPair`, with objects `pairFunction A₁ A₂`.
  `pair_mem_fppfPrecoverage` says that it is a covering family of `Scheme.fppfPrecoverage`.
- `isSheafFor_yoneda_of_mem` shows that for any covering family of `Scheme.fppfPrecoverage` and any
  scheme `Y`, the presheaf `yoneda.obj Y` satisfies the sheaf condition for that family. The
  proof uses Mathlib's instance that `Scheme.fppfTopology` is subcanonical.
- `hom_ext_of_pair` shows that two morphisms `X ⟶ Y` that agree after composing with `g₁` and with `g₂`
  are equal.
- In `exists_glue_of_pair`, let `a₁ : A₁ ⟶ Y` and `a₂ : A₂ ⟶ Y` agree on the fibre products
  `A₁ ×_X A₁`, `A₁ ×_X A₂` and `A₂ ×_X A₂`. Then some `a : X ⟶ Y` has `g₁ ≫ a = a₁` and
  `g₂ ≫ a = a₂`. Both statements come from `Presieve.isSheafFor_arrows_iff_pullbacks`. The
  compatibility on `A₂ ×_X A₁` follows from that on `A₁ ×_X A₂` via `pullbackSymmetry`.

## The square

`u : U ⟶ S` is an open immersion, `d : D ⟶ S` is étale and `z : Z ⟶ S` is a morphism such that
`pullback.snd d z` is an isomorphism. The hypothesis `hcov` says that every point of `S` is
in the range of `u` or of `z`. In the intended application `z` is the closed immersion of
the reduced complement of the image of `u`.

- `eq_of_comp_eq` shows that two morphisms `q₁ q₂ : T ⟶ D` with `q₁ ≫ d = t ≫ z = q₂ ≫ d` for some
  `t : T ⟶ Z` are equal. Both factor through `D ×_S Z ≅ Z`. `range_subset_range` says that
  the range of `z` lies in the range of `d`.
- `cover_pullback` states that for `f : X ⟶ S` the projections `X ×_S U ⟶ X` and `X ×_S D ⟶ X` are
  jointly surjective. They are flat and locally of finite presentation, since they are base
  changes of an open immersion and of an étale morphism.
- By `hom_ext`, a morphism out of `X` is determined by its restrictions to `X ×_S U` and
  `X ×_S D`.
- In `exists_glue`, let `a : X ×_S U ⟶ Y` and `b : X ×_S D ⟶ Y` agree on
  `(X ×_S U) ×_X (X ×_S D)`. Then they glue to a morphism `X ⟶ Y`.

## The proof of `exists_glue`

Write `g_U` and `g_D` for the two projections to `X`. On `(X ×_S U) ×_X (X ×_S U)` the two
projections coincide, because `g_U` is a monomorphism. It remains to see that the two
projections `p₁ p₂ : W ⟶ X ×_S D` from `W = (X ×_S D) ×_X (X ×_S D)` satisfy
`p₁ ≫ b = p₂ ≫ b`. This is checked with `hom_ext_of_pair` on the open immersions into `W` given by
its part over `U` and the diagonal of `g_D`. The diagonal is an open immersion because `g_D`
is étale, by Mathlib's instance for formally unramified morphisms.

- To check coverage, any point of `W` over the range of `z` lies in the range of the projection
  `W ×_S Z ⟶ W`. By `eq_of_comp_eq` the two composites `W ×_S Z ⟶ D` agree, so `p₁` and `p₂`
  agree on `W ×_S Z`. Hence `W ×_S Z ⟶ W` factors through the diagonal. The argument needs
  no points beyond this inclusion of ranges.
- On the diagonal, `p₁` and `p₂` both restrict to the identity.
- Over `U`, both `p₁` and `p₂` factor through `(X ×_S U) ×_X (X ×_S D)` with the same map to
  `X ×_S U`. The hypothesis on `a` and `b` then gives the equality.

The mathematical content is the familiar description of `D ×_S D` in an elementary
distinguished square as the union of the diagonal and the part over `U`. The page of
`Langlands.GroupScheme.FppfTorsor.EtaleExcisionStatement` explains this.
