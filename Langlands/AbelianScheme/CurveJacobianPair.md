# Jacobian pairs of smooth proper curves over a field

Module `Langlands.AbelianScheme.CurveJacobianPair`, namespace
`Langlands.AbelianScheme`. The module defines the Jacobian of a smooth proper
curve over a field together with the map `F : C ×_k C ⟶ J`,
`(P₁, P₂) ↦ [P₁] - [P₂]`. It proves that `F` is a `k`-morphism vanishing on the
diagonal and that every smooth proper geometrically connected curve has such a
pair. The Picard functors, Hilbert functors and the class `𝒪(D)` of a relative
effective divisor come from the `weil-conjectures` package of the pinned
environment (modules `WeilConjectures.AlgebraicGeometry.Picard.Jacobian` and
`WeilConjectures.AlgebraicGeometry.Hilbert.Curve`).

Throughout, `k` is a field in universe `u` and `c : C ⟶ Spec k` is a morphism
of schemes.

## Definitions

- `curveGraphDivisor c x hx`, for `c` separated, a `k`-scheme `T` and a
  `T`-point `x : T.left ⟶ C` over `k` (`hx : x ≫ c = T.hom`). It is the graph
  `Γ_x ⊆ C ×_k T` as a point of the Hilbert functor `Hilb¹_{C/k}(T)`
  (`AlgebraicGeometry.hilbertPresheaf c 1`). Its ideal sheaf is the kernel of
  the section `⟨x, 𝟙⟩ : T ⟶ C ×_k T`. The package lemma
  `AlgebraicGeometry.isHilbertSubscheme_ker_lift_id` shows that this closed
  subscheme is finite locally free of degree one over `T`.
- `curvePointDifference c x y hx hy`, for `c` smooth of relative dimension one
  and proper and two `T`-points `x, y`. It is the class
  `𝒪(Γ_x) ⊗ 𝒪(Γ_y)⁻¹ ∈ Pic (C ×_k T)`, where `𝒪(D)` is
  `AlgebraicGeometry.abelClass` (the dual of the ideal sheaf of `D`). It is an
  element of the degree-zero subfunctor
  `AlgebraicGeometry.picardSubfunctorDegree c 0` of the Picard presheaf
  `T ↦ Pic (C ×_k T)`. Every fibre has degree `1 - 1 = 0`, by
  `AlgebraicGeometry.abelClass_mem` and the additivity
  `AlgebraicGeometry.picardFibreDegree_mul`. On a geometric fibre it is the
  divisor class `[x] - [y]`.
- `curveDiagonalDifference c` is the class `curvePointDifference` for
  `T = C ×_k C`, over `k` through the first projection, and the two
  projections `x = pullback.fst c c`, `y = pullback.snd c c`. It is the
  universal family `[P₁] - [P₂]` of divisor classes on `C`, a class on
  `C ×_k (C ×_k C)`.
- `IsCurveJacobianPair c J F`, for `c` smooth of relative dimension one and
  proper, an abelian scheme `J` over `Spec k` and a morphism
  `F : pullback c c ⟶ J.X.left`. It holds if there is a representation
  `r : (picardFunctorDegree c 0).obj.RepresentableBy J.X` of the degree-zero
  Picard functor `Pic⁰_{C/k}` by `J` with two properties:
  - `IsPicardZeroMul c r`: the representation turns the tensor product of line
    bundles into the group law of `J`;
  - `F` is the underlying morphism of schemes of the point of `J` over
    `C ×_k C` that `r` assigns to the image of `curveDiagonalDifference c` in
    `Pic⁰_{C/k}(C ×_k C)`.

  Here `Pic⁰_{C/k}` (`AlgebraicGeometry.picardFunctorDegree c 0`) is the fppf
  sheafification on `k`-schemes of the degree-zero subfunctor of the Picard
  presheaf.

## Results

- `curveGraphDivisor_map`: for `φ : T' ⟶ T` over `k`, the pullback of `Γ_x`
  along `C ×_k T' ⟶ C ×_k T` is `Γ_{φ ≫ x}`. This is the package lemma
  `AlgebraicGeometry.ker_lift_id_comap_baseChangeMap`.
- `curvePointDifference_map`: the class `[x] - [y]` is compatible with base
  change. Pullback of line bundles is a group homomorphism
  (`AlgebraicGeometry.Scheme.Pic.mapHom`) and commutes with `𝒪(D)`
  (`AlgebraicGeometry.pic_map_abelClass`); then `curveGraphDivisor_map`
  applies.
- `curvePointDifference_val_eq_one`: if `x = y`, the class `[x] - [y]` is
  trivial.
- `homEquiv_symm_toSheafify_eq_one`: if `J` is a group object and `r` satisfies
  `IsPicardZeroMul c r`, the trivial class goes to the unit `1 : T ⟶ J`. With
  `a` the point of the trivial class, `IsPicardZeroMul` applied to `1 · 1 = 1`
  gives `a = a * a`, so `a = 1`.
- `IsCurveJacobianPair.comp_hom`: `F ≫ J.X.hom = pullback.fst c c ≫ c`. `F` is
  the underlying morphism of a morphism in `Over (Spec k)` out of
  `C ×_k C`, which lies over `k` through the first projection.
- `IsCurveJacobianPair.diagonal_comp`:
  `pullback.diagonal c ≫ F = c ≫ η[J.X].left`. Restricting along the diagonal
  `C ⟶ C ×_k C` (as a morphism over `k`) corresponds, through
  `RepresentableBy.comp_homEquiv_symm` and the naturality of sheafification,
  to pulling back the class. By `curvePointDifference_map` the pulled-back
  class is `[x] - [y]` with `x` and `y` both the diagonal composed with a
  projection, that is `𝟙 C`. It is therefore trivial, and
  `homEquiv_symm_toSheafify_eq_one` gives the unit of `J`. The underlying
  morphism of the unit `toUnit ≫ η` over `C` is `c ≫ η[J.X].left`.
- `exists_isCurveJacobianPair`: if `c` is smooth of relative dimension one,
  proper and geometrically connected, there are `J` and `F` with
  `IsCurveJacobianPair c J F`. The proof uses the package theorem
  `AlgebraicGeometry.exists_jacobian_of_geometricallyConnected`. It gives a
  commutative group object `J` over `Spec k` and a representation `r` of
  `Pic⁰_{C/k}` with `IsPicardZeroMul`, and `J` is proper, smooth of relative
  dimension equal to the arithmetic genus, and geometrically integral.
  Geometric integrality implies geometric irreducibility and hence geometric
  connectedness (the package instance
  `AlgebraicGeometry.GeometricallyConnected.of_geometricallyIrreducible`), so
  `J` is an abelian scheme. `F` is then defined from `r` as in
  `IsCurveJacobianPair`. The theorem depends only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`):

- §1 (PDF p. 2) defines, for a connected `k`-scheme `T`, the group
  `P⁰_C(T)` of invertible sheaves on `C × T` whose fibres have degree zero,
  modulo `q^* Pic(T)`. Theorem 1.1 (PDF p. 2) gives an abelian variety `J`
  with a morphism `ι : P⁰_C → J` that is an isomorphism whenever `C(T)` is
  nonempty. Every `k`-scheme `T` has the fppf covering `T_{k'} ⟶ T`, for a
  finite extension `k'/k` with `C(k')` nonempty, and `ι` is an isomorphism
  on every `T'` over it. Hence `ι` identifies the fppf sheafification of
  `P⁰_C` with (the functor of points of) `J`. The degree-zero subfunctor used
  here does not divide by `q^* Pic(T)`. Its sheafification is the same,
  because line bundles on `T` are locally trivial. So `IsCurveJacobianPair`
  asks that `J` be the Jacobian in the sense of Theorem 1.1, with the group
  law of `J` given by the tensor product of invertible sheaves.
- §2 (PDF p. 6) defines `f^P : C → J` for a rational point `P`. On points it
  is `Q ↦ [Q - P]`, the class of `L(Q) ⊗ L(P)⁻¹`. §6 (PDF p. 20) defines
  `F : C × C → J`, `(P₁, P₂) ↦ f^P(P₁) - f^P(P₂)`, notes that it does not
  depend on `P`, that it is defined over `k` whether or not `C` has a
  `k`-rational point, and that it is zero on the diagonal. On points
  `F(P₁, P₂)` is the class `[P₁ - P₂]` of `L(P₁) ⊗ L(P₂)⁻¹`. The definition
  here classifies the family of these classes over `C ×_k C`, the class
  `𝒪(Γ₁) ⊗ 𝒪(Γ₂)⁻¹` of the graphs of the two projections, directly over `k`
  and without a base point. `IsCurveJacobianPair.diagonal_comp` is Milne's
  remark that `F` is zero on the diagonal.
- For a curve of genus zero, `J = 0` (§2, PDF p. 6), and `F` is the zero
  map.
