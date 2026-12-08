# Stalk cohomology along a map of points and of special fibres

Module `Langlands.Correspondence.Laumon.PointStalkPullback`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.PointStalkHom` (the
description `pointSectionsHomEquiv` of stalk cohomology by morphisms, and its form
`pointSectionsHomEquiv_pointStalkAction` for stalk actions) and
`Langlands.CategoryTheory.TransportCoherence` (`transport_comp_map_comp`). It also imports the
tactics `fo_apply` and `transport_exact` of the `weil-conjectures` package.

The Library defines `pointStalkComplex Λ f C x` for a complex `C` on the special fibre of a strict
chart and a point `x : Spec F ⟶ strictChartSpecial ι f`. It is the complex `RΓ(Spec F, Lx^* C)`,
taken as the sections over `Spec ℤ` of the direct image along `Spec F → Spec ℤ`. The Library
also defines its arithmetic action `pointStalkAction`. This module compares such stalks over two
different charts. Let `s` be a map of special fibres, `m : Ls^* C ⟶ C₁`, and let `x`, `x₁` be
points with a map `e : Spec F₁ ⟶ Spec F` and `x₁ ≫ s = e ≫ x`. When the charts are over a finite
field `k` and a finite extension `k₁`, this is the map of stalks underlying the base change of
Laumon (1987), (2.5.2), p. 165. That text calls the commutation of local Fourier
transformations with base change immediate from the definitions. The module makes the stalk
part of it explicit.

## The map of stalks and its bijectivity

- `pointCoefficientPullback Λ e t`, for `t : Le^* D ⟶ D₁`, is the map
  `RΓ(Rπ_* D) ⟶ RΓ(Rπ₁_* D₁)` obtained by applying `RΓ` to a map `Rπ_* D ⟶ Rπ₁_* D₁`. That map
  is the transpose, under `Lπ₁^* ⊣ Rπ₁_*`, of the composite of the comparison
  `Lπ₁^* ≅ Le^* Lπ^*` of `e ≫ π = π₁`, of `Le^*` of the counit `Lπ^* Rπ_* D ⟶ D`, and of `t`.
  Here `π`, `π₁` are the structure maps to `Spec ℤ`.
- `pointSectionsHomEquiv_map_of_points`: for an arbitrary morphism `ψ : Rπ_* P ⟶ Rπ₁_* P'` of
  direct images from the two points, the map that `ψ` induces on degree-`n` cohomology becomes,
  under `pointSectionsHomEquiv`, the conjugate of postcomposition with `ψ` by the two
  adjunctions. With `Λ[-n]` the shifted unit on `Spec ℤ` (`specZUnitShift Λ n`), a morphism
  `v : Lπ^*(Λ[-n]) ⟶ P` is sent to the transpose under `Lπ₁^* ⊣ Rπ₁_*` of
  `v♯ ≫ ψ`, where `v♯ : Λ[-n] ⟶ Rπ_* P` is the transpose of `v` under `Lπ^* ⊣ Rπ_*`.
- `pointSectionsHomEquiv_pointCoefficientPullback`: `pointCoefficientPullback Λ e t` is `RΓ` of
  the map `Rπ_* D ⟶ Rπ₁_* D₁` built from `e` and `t` above. Applying the previous lemma to it
  and simplifying the transposes, the effect of `pointCoefficientPullback Λ e t` on degree-`n`
  cohomology is `v ↦ c ≫ Le^*(v) ≫ t`, with `c : Lπ₁^*(Λ[-n]) ⟶ Le^* Lπ^*(Λ[-n])` the
  comparison of `e ≫ π = π₁`.
- `leftDerivedUpperStarEquivalence`: derived pullback along an isomorphism of schemes is an
  equivalence of derived categories, with inverse the pullback along the inverse.
- `bijective_homology_pointCoefficientPullback`: if `e` and `t` are isomorphisms, the map is
  bijective on cohomology, because `v ↦ c ≫ Le^*(v) ≫ t` is a composite of bijections.
- `pointPullbackTransport` is the composite `Le^* Lx^* C ≅ Lx₁^* Ls^* C ⟶ Lx₁^* C₁` of the
  pullback comparison of the square `x₁ ≫ s = e ≫ x` with `Lx₁^*(m)`, and it is an isomorphism
  when `m` is. `pointPullbackTransport_eq` unfolds it.
- `pointStalkPullback Λ s m x x₁ e hx := pointCoefficientPullback Λ e (pointPullbackTransport …)`
  is the map of stalk complexes. By `bijective_homology_pointStalkPullback` it is bijective on
  cohomology when `e` and `m` are isomorphisms.

## Equivariance

`pointStalkPullback_pointStalkAction`: let `σ`, `σ₁` be Galois elements over the two charts. The
point maps `τ`, `τ₁` satisfy `x ≫ s_σ = Spec τ ≫ x` and `x₁ ≫ s_{σ₁} = Spec τ₁ ≫ x₁`, and the
squares `s_{σ₁} ≫ s = s ≫ s_σ` and `Spec τ₁ ≫ e = e ≫ Spec τ` commute. Suppose `m` carries the
action maps `act σ` to `act₁ σ₁` through the pullback comparison of the first square
(hypothesis `hact`). Then the induced map on degree-`n` cohomology intertwines
`pointStalkAction` of `σ` at `x` with that of `σ₁` at `x₁`.

Under `pointSectionsHomEquiv` both actions are the transports
`pointStalkSemilinearTransport` (`pointSectionsHomEquiv_pointStalkAction`). The statement then
reduces to `transport_comp_map_comp` of `TransportCoherence`, given two inputs:

- `specZ_comparison_of_eq`: the comparisons with `Spec ℤ` are compatible with the square
  `Spec τ₁ ≫ e = e ≫ Spec τ`.
- `pointPullbackTransport_semilinearTransport`: `pointPullbackTransport` intertwines the
  transported actions.

The second is a cube of commutative squares of schemes, with faces `x₁ ≫ s = e ≫ x`, the two
point squares, and the squares of `s` and of `e`. It is handled by the generic lemmas below.

- Category-level lemmas, stated for arbitrary functors and isomorphisms:
  `map_homEquiv_comp_comp_counit_comp_of_comparison`, `comp_map_comp_eq_of_assoc`,
  `commSq_of_eq_of_eq`, `paste_cube` and `transport_cube`. The last says that a cube of
  comparisons which pastes carries the transported action `pxσ ≫ Lx(act)` to
  `pxσ₁ ≫ Lx₁(act₁)`.
- Scheme-level instances over abstract schemes: `pullbackSquareComparison_hom_app_eq_compOfEq`,
  `leftDerivedUpperStarCompOfEq_toSpecZ_assoc`, `cube_commSq`, `cube_paste_front`,
  `cube_paste_back`, `pullbackSquareComparison_cube` (the two composites of pullback comparisons
  of a cube agree) and `pullbackSquareComparison_transport_cube`.
- `pointStalkSemilinearTransport_eq_comparison` restates the Library's
  `pointStalkSemilinearTransport_eq` with the instances of this module.

The implicit functors of the generic lemmas are passed by name when they are instantiated, and
some lemmas of `weil-conjectures` are applied through `transport_exact`. Both keep kernel
type checking of the instances fast.
