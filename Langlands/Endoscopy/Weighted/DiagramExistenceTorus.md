# Rational maximal tori conjugate to a rational maximal torus

The module `Langlands.Endoscopy.Weighted.DiagramExistenceTorus` proves that a
geometric conjugate of a rational maximal torus is again rational when its
twisting cocycle normalizes the torus. It is used in the construction of
rational diagrams for regular matching pairs.

## Statements

Throughout, `F ⊆ K` are fields, `A` denotes `CommAlgCat.of F K`, and for a group
scheme `G` over `Spec F` the `K`-points `G(K)` are `G.affinePoints A`, with the
Galois action `σ •` on coefficients.

- `DiagramExistence.affinePointsTarget_galois`: for a homomorphism `q : G ⟶ Q`
  over `F`, `σ ∈ Aut_F(K)` and `g ∈ G(K)`, the induced map on `K`-points
  commutes with `σ`: `q(σ • g) = σ • q(g)`.
- `DiagramExistence.exists_conjugate_torus`: let `K/F` be Galois with `K`
  algebraically closed, let `G` be a smooth affine group over `F`, let
  `t : T ⟶ G` be a maximal torus over `F` (`IsMaximalTorus t`), and let
  `m ∈ G(K)`. Suppose that for every `σ` conjugation by `m σ(m)⁻¹` maps
  `t(T(K))` into itself:

  for every `y ∈ T(K)` there is `y' ∈ T(K)` with
  `t(y') = (m σ(m)⁻¹) t(y) (m σ(m)⁻¹)⁻¹`.

  Then there are a commutative group scheme `T'` over `F`, a maximal torus
  `t' : T' ⟶ G` over `F` and an isomorphism `c : T'_K ≅ T_K` of base changes
  with `GeometricLie.ConjugatesTori K t' t m c`, that is
  `c ≫ t_K = t'_K ≫ Int(m)` as homomorphisms `T'_K ⟶ G_K`. On points,
  `t(c(y)) = m t'(y) m⁻¹`, so `t'_K` is the torus `m⁻¹ t(T_K) m`.

Classically this is the statement that the closed subgroup `m⁻¹ T_K m` of
`G_K` is defined over `F` because it is stable under `Gal(K/F)`: indeed
`σ(m⁻¹ T m) = σ(m)⁻¹ T σ(m) = m⁻¹ (m σ(m)⁻¹) T (m σ(m)⁻¹)⁻¹ m`, which is
`m⁻¹ T m` exactly when `m σ(m)⁻¹` normalizes `T`. The Galois criterion that
a Galois-stable closed subvariety is defined over the base field is in
Borel, *Linear Algebraic Groups*, 2nd ed., §AG.14.

## Proof

`affinePointsTarget_galois` is a direct computation: both sides are composites
of the same morphisms, by `affinePointsTarget_apply`,
`GaloisPoint.conjugate` and `affinePointMap_apply`.

The private lemma `range_conj_le` says: over an algebraically closed `K`, if
`t_K` is a closed subgroup with reduced source of finite type and conjugation
by a point `y` of `G_K` maps the `K`-points of `t` into themselves, then the
range of `t_K ≫ Int(y)` is contained in the range of `t_K`. It is
`SubgroupFunctor.range_le_of_algClosed_points`, with the point computation
done through `TransferFactor.basePoints` (the identification of rational points
of `G_K` with `G(K)`) and its compatibility with base change and with inner
automorphisms (`TransferFactor.basePoints_comp_baseChange`,
`TransferFactor.basePoints_comp_innerIso`).

For `exists_conjugate_torus`, write `x = m⁻¹` viewed as a rational point of
`G_K`.

1. `T_K` is smooth, hence reduced
   (`SmoothReducedProof.isReduced_of_smooth_over_field`), and `t_K` is a
   maximal torus of `G_K` (`maximalTorusBaseChange`), in particular a closed
   subgroup.
2. The twisting relation `σ(x) = x · (m σ(m)⁻¹)` holds, from
   `GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate` and
   `inv_mul_cancel_left`.
3. Conjugation by `m σ(m)⁻¹` preserves the range of `t_K`: one inclusion is
   `range_conj_le` with the hypothesis for `σ`; the other is `range_conj_le`
   for the inverse point, whose hypothesis comes from the hypothesis for
   `σ⁻¹` transported by `σ` (using `affinePointsTarget_galois`), followed by
   cancelling `Int(n) ≫ Int(n⁻¹)` (`innerIso_mul_hom`, `innerIso_one_hom`).
4. By
   `NormalizerCocycleRealizationReductionProof.range_radicalGaloisHom_comp_innerIso_eq`,
   steps 2 and 3 show that the range of `t_K ≫ Int(x)` is invariant under
   every Galois twist, and
   `Descent.GaloisInvariantClosedSubgroup.overlap_range_eq` turns this into
   the equality of the two pullbacks of the range to `K ⊗_F K`.
5. `t_K ≫ Int(x)` is a maximal torus (`IsMaximalTorus.comp_iso`), so
   `IsMaximalTorus.exists_descent_of_overlap_range_eq` gives a maximal torus
   `t' : T' ⟶ G` over `F` and an isomorphism `e : T'_K ≅ T_K` with
   `t'_K = e ≫ t_K ≫ Int(x)`. The isomorphism `c` is `e` regarded as an
   isomorphism of commutative group schemes
   (`NormalizerCocycleRealizationReductionProof.commIsoOfGrpIso`).
6. Finally `t'_K ≫ Int(m) = e ≫ t_K ≫ Int(m⁻¹) ≫ Int(m) = e ≫ t_K`: the two
   inner automorphisms combine into the inner automorphism of
   `m · m⁻¹ = 1` (`innerIso_mul_hom`, `mul_inv_cancel`, `innerIso_one_hom`),
   using
   `DiagramGeometricClassProof.basePoints_symm_eq_sectionOver` (the point
   `sectionOver K m` of `ConjugatesTori` is the rational point attached to `m`).
