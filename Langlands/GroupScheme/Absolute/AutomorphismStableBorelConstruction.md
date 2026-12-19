# A Borel subgroup containing the nonnegative weights of a generic cocharacter

Module `Langlands.GroupScheme.Absolute.AutomorphismStableBorelConstruction`, namespace
`Langlands.GroupScheme.AutomorphismStableBorel`.

## Purpose

In R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
proof of Lemma 7.3 (printed p. 50), the Lie algebra of a semisimple group is written as
`𝔟 + 𝔲⁻`, the Lie algebra of a Borel subgroup `B ⊇ T` plus the sum of the negative root spaces.
This module provides the replacement used in
`Langlands.GroupScheme.Absolute.AutomorphismStableBorelProof`, valid for any smooth connected
affine group over an algebraically closed field (no reductivity): a split maximal torus `T`
inside a Borel subgroup `B` and a cocharacter `ν` of `T` all of whose weight spaces of
nonnegative weight on `Lie(G)` lie in `Lie(B)`.

## Declarations

Group schemes are `GroupScheme (Spec (CommRingCat.of k))` for a field `k`.

- `isSolvable_carrier_of_isRepresentedBy hi U` — if `i : B ⟶ G` represents the subgroup functor
  `F` and the `U`-points of `B` form a solvable group, then so does `F.carrier U` (it is the
  image of `B(U)` under the homomorphism `x ↦ x ≫ i`).
- `isSolvable_points_of_isSolvableGroupScheme h` — if `H` is solvable (`IsSolvableGroupScheme H`,
  defined through the points of the base change to an algebraic closure `k̄`), then the points
  of `H` over `algebraicClosurePoint k` (that is, over `Spec k̄`) form a solvable group; the two
  groups of points correspond under `baseChangePointsEquiv`.
- `exists_isBorelSubgroup_weightSpace_nonneg_le G` — **main result.** Let `k` be algebraically
  closed and `G` a smooth affine group scheme over `k` with connected underlying space. There
  are a commutative group scheme `T`, a group scheme `B`, morphisms `iB : B ⟶ G` and
  `t : T ⟶ B`, and a cocharacter `ν` of `T` such that `T` is a split torus, `t ≫ iB` is a
  maximal torus of `G`, `iB` is a Borel subgroup of `G`, `B` is affine over `k`, and for every
  `n : ℕ` the weight space of weight `n` of `𝔾_m` acting on `Lie(G)` through
  `ν ≫ t ≫ iB` lies in the image of the differential `Lie.targetMapLinear iB k`.

  The affineness of `B` is stated as an existential `∃ _ : IsAffineHom B.X.hom, …` so that the
  differential `Lie.targetMapLinear iB k`, which needs this instance, can be written in the
  statement.

## Proof of `exists_isBorelSubgroup_weightSpace_nonneg_le`

1. `TorusExistence.exists_isMaximalTorus` gives a maximal torus `j : T ⟶ G`. Over an
   algebraically closed field it is split (`IsTorus.isSplitTorus_of_finiteGaloisSplitting`
   with `torusFiniteGaloisSplitting`).
2. `genericCocharacterOfIsSplitTorus` gives a generic cocharacter `ν` of `T` for `j`; put
   `χ = ν ≫ j`. By `IsSplitTorus.dynamicCentralizer_eq_torusCentralizer`, the centralizer
   `Z(χ)` equals the centralizer of `T`.
3. The dynamic parabolic `P(χ)` is represented by the closed subgroup
   `Dynamic.Affine.parabolicHom χ : P ⟶ G` (`Dynamic.Affine.isRepresentedBy_parabolicHom`,
   `Dynamic.Affine.isClosedSubgroup_parabolicHom`); `P` is smooth (`dynamicSmooth`) and has
   connected underlying space (`dynamicConnected`).
4. `exists_isCartanSubgroup_of_isMaximalTorus` represents the centralizer of `T` by a Cartan
   subgroup `C`, which is nilpotent by `cartanStructure`, hence solvable. So the
   `k̄`-points of `Z(χ)` form a solvable group (the two lemmas above), and
   `isSolvableGroupScheme_of_isRepresentedBy_parabolic` shows that `P` is solvable.
5. `BorelExistence.exists_isBorelSubgroup_containing` gives a Borel subgroup `iB : B ⟶ G` and
   `f : P ⟶ B` with `f ≫ iB = parabolicHom χ`. The torus factors through `P`
   (`range_le_torusCentralizer` and `Dynamic.centralizer_le_parabolic`), hence through `B`, as
   `t`; maximality of `t ≫ iB = j` is that of `j`.
6. By `dynamicLie`, every Lie vector in `⨆ n ≥ 0, 𝔤_n(χ)` lies in the Lie algebra of `P(χ)`,
   that is, comes from `lieKernel P k`; pushing it through `f` exhibits it in the image of
   `Lie.targetMapLinear iB k` (`Lie.targetMapLinear_comp`).
