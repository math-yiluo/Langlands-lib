# The connected fixed group from reductivity and component-group torsion

This module proves `Langlands.Endoscopy.Weighted.primeToFixed_of`:

```lean
theorem primeToFixed_of (h1 : FiniteOrderFixedReductiveStatement.{u})
    (h2 : FiniteOrderFixedComponentStatement.{u}) : PrimeToFixedStatement.{u}
```

`PrimeToFixedStatement`, from [`PrimeToFixed`](PrimeToFixed.md), concerns a connected
reductive group `G` over a `p`-adic field `F` of characteristic zero and an automorphism
`α` with `α ^ m = 1`, `0 < m` and `p` coprime to `m`. It asserts that a connected open
subgroup `D` of a representative of the fixed subgroup of `α` exists, and that every such
`D` is a closed connected reductive subgroup of `G` whose rational points form a closed
subgroup of `G(F)`, whose tangent space is the fixed subspace of the tangent map `σ` of `α`
(with `σ ^ m = 1`), and whose topologically unipotent rational points are exactly the
topologically unipotent `α`-fixed points of `G(F)`.

The two hypotheses are the statements
- `FiniteOrderFixedReductiveStatement`, in
  [`FiniteOrderFixedReductiveStatement`](../../GroupScheme/FiniteOrderFixedReductiveStatement.md):
  a closed representative `C` of the fixed subgroup of a finite-order automorphism of order
  invertible in the field is smooth, with connected reductive identity component
  (Prasad–Yu 2002, Theorem 2.1; Conrad–Gabber–Prasad, Propositions A.8.10(2) and A.8.12);
- `FiniteOrderFixedComponentStatement`, in
  [`FiniteOrderFixedComponentStatement`](../../GroupScheme/FiniteOrderFixedComponentStatement.md):
  in characteristic zero, for a prime `ℓ` coprime to `m`, a rational point of `C` whose
  `ℓ`-th power lies in the identity component lies in it.

The hypothesis `WaldspurgerGroupBound F G` of `PrimeToFixedStatement` is not used.

## Auxiliary results

All in `Langlands.Endoscopy.Weighted`, over a field `k`:

- `isClosedImmersion_of_isOpenImmersion_of_connectedSpace`: a homomorphism `j : D ⟶ C`
  from a connected group scheme which is an open immersion into a smooth affine group
  scheme is a closed immersion. Its range lies in the identity component of `C`
  (`IdentityComponent.range_subset_identitySet`) and contains it
  (`RelativeIdentityComponent.identitySet_subset_range_of_open`), so it is the clopen set
  `IdentityComponent.identitySet C`; an open immersion with closed range is a closed
  immersion (`IsClosedImmersion.of_isPreimmersion`).
- `targetMapLinear_aut_pow`: the tangent map `Lie.targetMapLinear` of `(α ^ n).asIso.hom`
  is the `n`-th power of that of `α.asIso.hom`, by induction using
  `Lie.targetMapLinear_comp`.
- `lie_endomorphismFixedSubgroup`: the tangent submodule
  `(endomorphismFixedSubgroup f).lie k` is the kernel of `1 - Lie.targetMapLinear f k`,
  directly from `SubgroupFunctor.mem_lie` and `mem_endomorphismFixedSubgroup`.

## Proof of `primeToFixed_of`

- **Existence.** `endomorphismFixedSubgroup_isClosedRepresentable` gives a closed
  representative `c : C ⟶ G` (an affine group scheme is separated). The first hypothesis
  makes `C` smooth, and `identityComponentι C ≫ c` with the open immersion
  `identityComponentι C` is a connected fixed group.
- **Setting.** For a connected fixed group `i = j ≫ c` with `D` connected, `c` a
  representative and `j` an open immersion, `c` is closed by
  `SubgroupFunctor.IsRepresentedBy.isClosedSubgroup_of_isClosedRepresentable`. The first
  hypothesis makes `C` smooth with connected reductive identity component. By the first
  auxiliary result `j` is also a closed immersion, so
  `IdentityComponent.isoOfIsOpenImmersion` identifies `D` with `identityComponent C` over
  `C`.
- **Closed subgroup and reductivity.** `i` is a composite of closed immersions
  (`IsClosedSubgroup.comp`), and `D` is connected reductive by
  `IsConnectedReductive.of_iso`.
- **Closed rational points.** `isClosedEmbedding_rationalPointMap` applies to the closed
  immersion `i`.
- **Order of `σ`.** `σ ^ m` is the tangent map of `α ^ m = 1`, the identity.
- **Tangent space.** `SubgroupFunctor.lie_eq_range` identifies the fixed subspace
  (third auxiliary result) with the range of the tangent map of `c`. The tangent map of
  `i` is that of `c` composed with that of `j`, which is surjective by
  `Lie.targetMapLinear_surjective_of_smooth` since an open immersion is smooth.
- **Unipotent lifts, backward.** The range of `c` lies in the fixed subgroup, so
  `c ≫ α = c` (`range_le_endomorphismFixedSubgroup_iff`) and every point of `D(F)` maps to
  a fixed point.
- **Unipotent lifts, forward.** A fixed point `g` lies in the image of `C(F)`
  (`SubgroupFunctor.rationalPoints_eq_range`), say `g = c(g')`. As `C(F) → G(F)` is a
  closed embedding, `g' ^ (p ^ n) → 1` in `C(F)`. The map `D(F) → C(F)` is an open
  embedding (`isOpenEmbedding_rationalSchemePointMap` with
  `rationalPointTopology_eq_rationalSchemeTopology`), so some `g' ^ (p ^ n)` lies in its
  image, which is the image of the identity component of `C` by the isomorphism above.
  The residue characteristic `p` is prime (`CharZeroLocalField.residueChar_prime`) and
  coprime to `m`, so `n` applications of the second hypothesis with `ℓ = p` give
  `g' = j(u)` for some `u ∈ D(F)`. Finally `u` is topologically unipotent because
  `D(F) → G(F)` is a closed embedding.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
