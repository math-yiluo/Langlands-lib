# The Abel difference map of a curve

Module `Langlands.AbelianScheme.CurveAbelDifference`, namespace
`Langlands.AbelianScheme`. For a smooth proper curve `c : C ⟶ Spec k` over a
field, the module defines the class `𝒪(D) ⊗ 𝒪(E)⁻¹` of two points `D, E` of the
Hilbert functor `Hilb^d_{C/k}` and the Abel difference map
`H ×_k H ⟶ J`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`, from a scheme `H` representing
`Hilb^d_{C/k}` to a scheme `J` representing the degree-zero Picard functor
`Pic⁰_{C/k}`. The Hilbert and Picard functors and the class `𝒪(D)` come from
the `weil-conjectures` package of the pinned environment: `hilbertPresheaf`
is defined in `WeilConjectures.AlgebraicGeometry.Hilbert.Defs`, and
`picardSubfunctorDegree`, `picardFunctorDegree`, `abelClass` and the lemmas
about them used below in `WeilConjectures.AlgebraicGeometry.Picard.Jacobian`.

Throughout, `k` is a field in universe `u`, `c : C ⟶ Spec k` is smooth of
relative dimension one and proper, and `d` is a natural number.

## Definitions

- `curveDivisorDifference c D E`, for an object `T` of `Over (Spec k)` and two
  points `D, E` of `Hilb^d_{C/k}(T)` (`AlgebraicGeometry.hilbertPresheaf c d`).
  It is the class `𝒪(D) ⊗ 𝒪(E)⁻¹ ∈ Pic (C ×_k T)`, where `𝒪(D)` is
  `AlgebraicGeometry.abelClass c D`, the class of the dual of the ideal sheaf of
  `D`. It is an element of the degree-zero subfunctor
  `AlgebraicGeometry.picardSubfunctorDegree c 0` of the Picard presheaf
  `T ↦ Pic (C ×_k T)`: by `AlgebraicGeometry.abelClass_mem` both classes have
  fibrewise degree `d`, and the fibrewise degree is additive
  (`AlgebraicGeometry.picardFibreDegree_mul`), so every fibre has degree
  `d - d = 0`. For `d = 1` and the graphs of two `T`-points it is the class
  `curvePointDifference` of `Langlands.AbelianScheme.CurveJacobianPair`.
- `curveAbelDifferenceMap c r e`, for an object `J` of `Over (Spec k)` with a
  representation `r : (picardFunctorDegree c 0).obj.RepresentableBy J` of
  `Pic⁰_{C/k}` (the fppf sheafification of `picardSubfunctorDegree c 0`) and an
  object `H` of `Over (Spec k)` with a representation
  `e : (hilbertPresheaf c d).RepresentableBy H`. It is the morphism
  `H ⊗ H ⟶ J` in `Over (Spec k)` (the product `H ×_k H`) that `r` assigns to
  the image in `Pic⁰_{C/k}(H ×_k H)` of
  `curveDivisorDifference c D₁ D₂`, where `D₁ = e.homEquiv (fst H H)` and
  `D₂ = e.homEquiv (snd H H)` are the pullbacks of the universal divisor along
  the two projections.

## Results

- `curveDivisorDifference_map`: for `φ : T' ⟶ T` over `k`, the pullback of
  `curveDivisorDifference c D E` along `C ×_k T' ⟶ C ×_k T` is
  `curveDivisorDifference c D' E'` with `D', E'` the pullbacks of `D, E` in
  `Hilb^d_{C/k}(T')`. Pullback of line bundles is a group homomorphism
  (`AlgebraicGeometry.Scheme.Pic.mapHom`) and commutes with `𝒪(D)`
  (`AlgebraicGeometry.pic_map_abelClass`).
- `lift_comp_curveAbelDifferenceMap`: for points `D, E` of `Hilb^d_{C/k}(T)`,
  the composite of `lift (e.homEquiv.symm D) (e.homEquiv.symm E) : T ⟶ H ⊗ H`
  with `curveAbelDifferenceMap c r e` is the point of `J` that `r` assigns to
  the image of `curveDivisorDifference c D E` in `Pic⁰_{C/k}(T)`. So the Abel
  difference map sends `(D, E)` to `[𝒪(D) ⊗ 𝒪(E)⁻¹]`. The proof composes
  `RepresentableBy.comp_homEquiv_symm`, the naturality of the sheafification
  map, `curveDivisorDifference_map` and `RepresentableBy.homEquiv_comp`.

## Mathematical origin

J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Theorem 3.13 (PDF p. 13)
identifies the symmetric power `C^(d)` with the scheme representing the functor
of relative effective divisors of degree `d`, that is with `Hilb^d_{C/k}`
(Remark 3.15). Section 5 (PDF p. 16) studies the map `f^(d) : C^(d) ⟶ J`,
`D ↦ [D - dP]`, for a `k`-rational point `P` of `C`. The Abel difference map
`(D, E) ↦ [D - E]` is `f^(d)(D) - f^(d)(E)` whenever such a point exists, and
is defined without one.
