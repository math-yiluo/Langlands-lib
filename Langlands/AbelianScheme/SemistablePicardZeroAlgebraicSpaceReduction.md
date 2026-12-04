# Assembling the semistable Picard identity algebraic space

`semistablePicardZeroAlgebraicSpace_of_separated` proves that
`SemistablePicardZeroSeparatedStatement` implies
`SemistablePicardZeroAlgebraicSpaceStatement`.

The hypothesis is the closed diagonal statement. Let `V` be a discrete
valuation ring, `f : X ⟶ Spec V` a semistable curve, and `A` a subfunctor of
the relative Picard functor whose inclusion is an open immersion and which
satisfies `IsPicardFibreIdentity f A`. Then the diagonal of `A` is a closed
immersion.

The conclusion is the algebraic-space statement. For every discrete valuation
ring `V` and every semistable curve `f : X ⟶ Spec V` there are:

- an fppf sheaf `H` on schemes over `Spec V`;
- a presheaf `G` of commutative groups with `ι : G ⋙ forget ≅ H`;
- a morphism `ψ : H ⟶ Pic_{X/V}`.

These satisfy six conditions:

1. `ψ` is an open immersion.
2. On `T`-points for every `T` over `Spec V`, `ψ ∘ ι` is a group
   homomorphism into `picardFunctorGrp f`.
3. `H` is an algebraic space.
4. The diagonal of `H` is a closed immersion.
5. `H` has an étale surjective atlas by a scheme that is smooth and
   quasi-compact over `Spec V`.
6. For every field `K` and every `t : Spec K ⟶ Spec V`, every scheme over
   `Spec K` that represents the restriction of `H` is connected.

## Proof

`semistablePicardSmoothSpace` gives the representable diagonal of the Picard
sheaf and an étale surjective atlas with smooth scheme source.
`smoothFieldPicardRestriction` gives a smooth representing scheme for every
field restriction. With these inputs, the open fibrewise identity subgroup
theorem `smoothGroupFibreIdentity` produces a subfunctor `A` of the Picard
functor. It has four properties:

- its inclusion is an open immersion;
- its values are the carriers of subgroups `J T`;
- it has an étale surjective atlas by an affine scheme that is smooth over
  `Spec V`;
- it satisfies `IsPicardFibreIdentity f A`.

The witness `H` is the open subspace of the Picard algebraic space cut out by
`A`, and `ψ` is the inclusion `A.ι`. These choices give the six conditions as
follows.

- **Group structure (condition 2).** The private construction
  `subgroupPresheaf` makes the subgroups `J T` into a presheaf of commutative
  groups. Commutativity of the Picard group law comes from commutativity of
  tensor product of line bundles, preserved by sheafification
  (`CategoryTheory.sheafify_mul_comm`). `subgroupPresheafIso` identifies the
  underlying presheaf with `A`, so the inclusion is the subgroup inclusion on
  every test scheme.
- **Algebraic space and closed diagonal (conditions 1, 3 and 4).** The open
  subspace construction gives that `H` is an algebraic space and that `ψ` is
  an open immersion. The hypothesis, applied to `A`, gives the closed
  diagonal.
- **Smooth quasi-compact atlas (condition 5).** The affine smooth atlas of `A`
  is quasi-compact over the affine base `Spec V`.
- **Connected field fibres (condition 6).** Over a field `K`, the private
  construction `fieldIdentityRepresentation` uses `IsPicardFibreIdentity`.
  Factorization through the open connected component of the identity in the
  smooth field Picard scheme is then the same as membership in `A`. That
  component therefore represents the restriction of `H`. Any other
  representing scheme is isomorphic to it over `K`, so it is connected.

## Sources

The smooth Picard space and its fibrewise identity component are those of
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.4 (printed pp. 232–233,
PDF pp. 239–240). The assembled object is the one asserted in §9.4, Theorem 1
(printed p. 259, PDF p. 266). The source proves that theorem through §9.3,
Theorem 7. The proof here instead assembles the open identity subgroup
theorem and the closed diagonal.
