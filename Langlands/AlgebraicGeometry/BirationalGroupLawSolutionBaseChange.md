# Base change of solutions of birational group laws

The module `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionBaseChange` shows that a
solution (`BirationalGroupLaw.Solution`) of a birational group law `m` on `f : X ⟶ S` base
changes, along any cartesian square `h : IsPullback a f' f g` with `X' = X ×_S S'`, to a
solution of the base-changed law `m.baseChange h` of
`Langlands.AlgebraicGeometry.BirationalGroupLawBaseChange`. All schemes are in one universe
`u`; the morphism `g : S' ⟶ S` is arbitrary.

## Two facts on products of points

- `overMul_left_congr`: for a monoid object `M` over `S` and morphisms of schemes, the scheme
  morphism underlying `lift (Over.homMk x) (Over.homMk y) ≫ μ[M]` depends only on the morphisms
  `x`, `y` and on the structure morphism of the test scheme, not on how these are written.
- `baseChange_mul_fst`: for a group scheme `G` over `S` and two points `x`, `y` of
  `G ×_S S' = (GroupScheme.baseChange g).obj G` over the same morphism `t : T ⟶ S'`, the
  projection to `G` of their product is the product of their projections, as points over
  `t ≫ g`. This is the multiplicativity of the Library's
  `Langlands.GroupScheme.baseChangePointsEquiv` (module
  `Langlands.AbelianScheme.KernelBaseChange`), the pullback adjunction on points.

## The base-changed solution

For `σ : m.Solution`, `σ.baseChange h : (m.baseChange h).Solution` has

- group `(GroupScheme.baseChange g).obj σ.group` (`baseChange_group`); it is smooth,
  separated, locally of finite type and quasi-compact over `S'` because these properties are
  stable under base change;
- domain `a ⁻¹ᵁ σ.domain` (`baseChange_domain`), fibrewise dense by
  `FibreGenerizationDense.of_isPullback`;
- embedding `baseChangeEmbedding σ h` (`baseChange_embedding`), the morphism into
  `σ.group ×_S S'` with components the restriction of `a` followed by `σ.embedding` and the
  structure morphism to `S'` (`baseChangeEmbedding_fst`, `baseChangeEmbedding_snd`).

`isPullback_baseChangeEmbedding` shows that the base-changed embedding is the base change of
`σ.embedding` along the projection `σ.group ×_S S' ⟶ σ.group` (pasting
`isPullback_morphismRestrict` with `h` and cancelling the pullback square of the group). Hence it
is an open immersion, and its image contains the preimage of the image of `σ.embedding`, which
gives fibrewise density of the image.

`baseChange_mul_eq` is the compatibility `mul_eq`. Given test points of the domains of the
base-changed law and solution, their images in the domains of `m` and `σ` satisfy the hypotheses
of `σ.mul_eq`. Two morphisms into `σ.group ×_S S'` agree when their two components agree: the
components in `σ.group` agree by `σ.mul_eq` together with `baseChange_mul_fst` and
`overMul_left_congr`, and the components in `S'` agree because both products lie over the given
structure morphism of the test scheme.

## Provenance

This is an internal construction. Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.5, proof of Corollary 2, printed pp. 157–158 (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page `p + 7`), compare
the two pullbacks of the solution `G'` over `R' ⊗_R R'`, which are solutions of the law obtained
by base change; the module provides these base changes for the Library's definitions.
