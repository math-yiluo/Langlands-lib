# Uniqueness of ordered coordinates on restriction rays

`RestrictedRootRayProductInjectiveStatement` concerns building data `BG`
and `BH` of two groups over the maximal unramified extension and a
homomorphism `q` from the lower maximal split torus to the upper one, such
that `q` pulls every upper relative root back to a lower relative root.
Write `Q` for the composite of `q` with the upper torus inclusion. For a
lower cocharacter `ν` and an injective enumeration `α` of the indivisible
`ν`-positive lower roots, the map

  (u₁, …, uₙ) ↦ u₁ ⋯ uₙ,  uᵣ ∈ U_Q(α r),

is injective on rational points. Here `U_Q(α r)` is
`rootGroupPoints Q (α r)`, the rational points of the relative root
subgroup `RelativeRoot.subgroup Q (α r)` of the upper group for the action
of the lower torus through `Q`.

## Proof

1. **Support.** By `mem_roots_comp_iff`, a root of the action through `Q`
   is the pullback along `q` of an upper root. The hypothesis on `q`
   therefore places the roots of this action among the lower relative
   roots.
2. **Disjoint rays.** The lower relative root system
   (`relativeRootSystem`) and
   `RelativeRoot.disjoint_cyclicTail_indivisibleRoots` show that the
   positive integral rays of distinct indivisible lower roots are disjoint.
3. **Ordered product.** With these inputs,
   `dynamicRootProductOfLargerSupport` gives closed smooth representatives
   of the factors `U_Q(α r)` and of a unipotent subgroup. It also gives a
   scheme isomorphism from the product of the factors to that subgroup,
   whose composite with the monic subgroup inclusion is the ordered
   multiplication map. Hence ordered multiplication of the represented
   factors is a monomorphism of schemes.
4. **Points.** `mono_orderedMultiplication_iff` turns this monomorphism
   into injectivity of ordered multiplication on points of the factors. The
   identifications `IsRepresentedBy.pointsEquiv` and
   `pointsEquiv_symm_comp` carry this to the rational-point subgroups
   `U_Q(α r)`.

## Source

This is the uniqueness used to group the sign factors in the proof of
Proposition 12.8.5 of Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), printed pp. 462–463 (PDF pp. 493–494). Collection of the
filtered factors is the separate statement of Proposition 7.3.12(3),
printed p. 250 (PDF p. 281). Kaletha–Prasad apply uniqueness of the
product decomposition implicitly. Here it is proved for the unfiltered
restricted ray groups, which contain the filtered ones.
