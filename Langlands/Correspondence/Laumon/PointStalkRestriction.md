# Restriction of a direct image to a point

Module `Langlands.Correspondence.Laumon.PointStalkRestriction`, namespace
`Langlands.Henniart.Laumon`. It imports `DeckBaseChange`, `DerivedPullbackCoherence` and
`PointStalkGalois` (in `Langlands.Correspondence.Laumon`),
`Langlands.Tactic.AbstractDefinitionalEquality` and weil-conjectures'
`SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Tensor`.

Let `c : Y₁ ⟶ Y₂` be a map of schemes, `x₁`, `x₂` points of `Y₁`, `Y₂` with `x₁ ≫ c = x₂`, and
`m : C₂ ⟶ Rc_* C₁` a map of complexes. The restriction of `m` to the stalks is
`r = L(x₂)^* m`, followed by the pullback compositor of `x₁ ≫ c = x₂` and `L(x₁)^*` of the
counit `Lc^* Rc_* C₁ ⟶ C₁`. This module proves that this restriction is natural in `m` and
compatible with actions. If `m` intertwines actions through the base change map, then `r`
intertwines the induced actions on stalk complexes.

## Statements

Abstract adjunctions: `adj : L ⊣ R` with `R : C₁ ⥤ C₂`, functors `P₁ : C₁ ⥤ D`, `P₂ : C₂ ⥤ D`
and an isomorphism `θ : P₂ ≅ L ⋙ P₁`.

- `pullback_counit_naturality`. For maps `m : N ⟶ R M`, `m' : N' ⟶ R M'`, `α : M ⟶ M'`,
  `β : N ⟶ N'` with `m ≫ R α = β ≫ m'`, the restrictions
  `P₂ m ≫ θ_{R M} ≫ P₁ (ε_M)` and the corresponding map for `m'` commute with `P₁ α` and `P₂ β`.

Schemes, with an arbitrary commutative condensed coefficient ring `Λ`. Let `P = Spec F` for a
commutative ring `F` and `z : P ⟶ Spec ℤ` its structure map.

- `pointSectionsAction`. For an endomorphism `d` of `P` and a map `s : Ld^* C ⟶ C` of complexes
  on `P`, the map of derived sections of `Rz_* C` obtained from `s`: transpose the composite
  `Lz^* Rz_* C ⟶ Ld^* Lz^* Rz_* C ⟶ Ld^* C ⟶ C` of the pullback compositor of `d ≫ z = z`,
  `Ld^*(ε_C)` and `s` along `Lz^* ⊣ Rz_*` and apply the derived sections functor.
- `pointSectionsAction_naturality`. If `r : C ⟶ C'` satisfies `Ld^* r ≫ s' = s ≫ r`, then the
  sections of `Rz_* r` intertwine `pointSectionsAction d s` and `pointSectionsAction d s'`.
- `pointStalkAction_eq_sectionsAction`. The point action `pointStalkAction` (module
  `PointStalkGalois`) of `σ` at a point `x : P ⟶` of the special fibre, compatible with a ring
  map `τ : F → F`, is `pointSectionsAction` of `Spec τ` applied to the semilinear transport
  `pointStalkSemilinearTransport`.
- `pointStalkSemilinearTransport_eq_inv`. For the commutative square
  `sq : Spec τ ≫ x = x ≫ s_σ`, the semilinear transport is the inverse of the pullback square
  comparison of `sq` at `C`, followed by `Lx^*` of the action `act σ`.
- `pointStalkAction_eq_pullbackComparison`. Consequently the point action is
  `pointSectionsAction` of `Spec τ` applied to this inverse comparison followed by
  `Lx^*(act σ)`.
- `pointStalkRestriction_intertwines`. Let `f₁ : X₁ ⟶ Spec A`, `f₂ : X₂ ⟶ Spec A` be
  arithmetic charts over `Spec A`, with strict charts obtained by base change along the map
  `Spec (endStrictRing k) ⟶ Spec A` induced by `ι`. Let `C₁`, `C₂` be complexes on the special
  fibres of these strict charts, with families of actions `act₁`, `act₂`
  (maps `L(s_σ)^* Cᵢ ⟶ Cᵢ`). Let `x₁`, `x₂` be points `Spec F ⟶` of the special fibres and
  `c` a map of special fibres with `x₁ ≫ c = x₂`. Let `τ : F → F` be a ring map, and assume the
  points are compatible with `σ` and `τ` (`h₁`, `h₂`). Let `sq` be a commutative square of `c`
  with the two Galois automorphisms. Let `m : C₂ ⟶ Rc_* C₁` satisfy
  `L(s_σ)^* m ≫ (base change of sq) ≫ Rc_*(act₁ σ) = act₂ σ ≫ m`. Then the map induced by the
  restriction `r` on stalk complexes intertwines the point actions `pointStalkAction` of `σ` at
  `x₁` and at `x₂`.

## Proofs

`pullback_counit_naturality`. Naturality of the counit at `α` and of `θ` at `R α`.

The derived categories make direct rewriting expensive: Lean's kernel may unfold the derived
functors when it compares a composite functor applied to an object with the iterated
application. The scheme statements are therefore obtained from abstract lemmas (private in this
module) about arbitrary categories, functors and adjunctions. Their applications are checked as
auxiliary theorems, and for `pointStalkSemilinearTransport_eq_inv` by
`Langlands.Tactic.applyWithOpaque` with the derived functors, compositors and pullback
comparisons held opaque.

- `pullback_counit_intertwines` (private) is the abstract intertwining statement. The actions
  are given by endofunctors `A₁`, `A₂`, `H` with isomorphisms `ρ₁ : A₁ ⋙ P₁ ≅ P₁ ⋙ H`,
  `ρ₂ : A₂ ⋙ P₂ ≅ P₂ ⋙ H` and `ρ : A₂ ⋙ L ≅ L ⋙ A₁`. If `θ` is compatible with them, and the
  transpose of a map `b : A₂ R ⟶ R A₁` under the counit is `ρ` followed by `A₁` of the counit,
  then an equation `A₂ m ≫ b ≫ R α = β ≫ m` gives the intertwining equation for the
  restriction. The proof transposes `m` along the adjunction (`m₀ = L m ≫ ε`) and uses the
  naturality of `ρ`, `ρ₁`, `θ` and the counit.
- `sections_intertwines` (private) transposes an intertwining equation along an adjunction,
  using naturality of `Adjunction.homEquiv`. It gives `pointSectionsAction_naturality`.
- `pointStalkAction_eq_sectionsAction` is `pointStalkAction_eq_transport` from
  `PointStalkGalois`.
- `pointStalkSemilinearTransport_eq_inv` combines `pointStalkSemilinearTransport_eq` from
  `PointStalkGalois`, which writes the transport with the comparison of the flipped square, and
  weil-conjectures' `pullbackSquareComparison_flip`, through a private lemma replacing an
  isomorphism by the inverse of its symmetric.
- `pointStalkAction_eq_pullbackComparison` composes the two previous equations.
- `pullback_counit_intertwines_of_commSq` (private) is the scheme form of the abstract
  intertwining statement. There `ρ₁`, `ρ₂`, `ρ` are the pullback comparisons of the commutative
  squares of the points and of `sq`. The compatibility of `θ` is weil-conjectures'
  `pullbackSquareComparison_hom_app_paste_of_eq`. The transpose of the base change map is
  `map_baseChangeMap_app_comp_counit_ambient`.
- `pointStalkRestriction_intertwines`. Rewrite both point actions by
  `pointStalkAction_eq_pullbackComparison`, and apply `pointSectionsAction_naturality` to the
  equation given by `pullback_counit_intertwines_of_commSq`.
