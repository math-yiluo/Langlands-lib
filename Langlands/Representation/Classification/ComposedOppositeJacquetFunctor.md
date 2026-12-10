# The composed opposite Jacquet functor is exact

Module `Langlands.Representation.Classification.ComposedOppositeJacquetFunctor`.

## Declarations

Fix a p-adic field `F` with topological datum `T`, a block shape `B` of `n` and a block
refinement `S` of `B`.

- `Langlands.ComposedOppositeJacquet.functor T B S` is the functor from smooth complex
  representations of `GL_n(F)` to algebraic representations of the refined Levi
  `refinedLevi F.Carrier B S`, sending `A` to
  `Rep.of (T.normalizedComposedOppositeJacquet B S A.representation)` and an intertwiner
  to `T.normalizedComposedOppositeJacquetMap`. `functor_obj` records its objects.
- `functor_additive` checks additivity on quotient representatives.
  `functor_preservesEpimorphisms` uses right exactness of coinvariants
  (`coinvariants_map_surjective`) to show preservation of surjections.
- `functor_range_subtype_eq_ker_mkQ` shows that on the canonical sequence
  `0 → U → I → I/U → 0` of a subrepresentation, the image of the mapped inclusion is the
  kernel of the mapped quotient map (`coinvariants_map_range_eq_ker`).
- `composedMap_transitivity` shows that the equivalences of
  `Parabolic.normalizedOppositeRefinementTransitivity` intertwine the
  composed map of an intertwiner `f` with the refined map of its coarse map
  `CuspidalJacquetMultiplicity.oppositeMap T B f`. Both sides are computed on iterated
  quotient classes.
- `functor_preservesMonomorphisms` uses `composedMap_transitivity` to express the composed
  map of an injection by applying refinement to the coarse map. The coarse map is injective
  (`CuspidalJacquetMultiplicity.oppositeFunctor_preservesMonomorphisms`). Its target is
  smooth (`Geometric.isSmooth_oppositeJacquet`), so the refined map is injective
  (`normalizedRefinedOppositeJacquetMap_injective`).

## Provenance

This proof of exactness for the composed opposite Jacquet quotient combines the Library's
exactness and transitivity results. See Bernstein–Zelevinsky, *Representations of the
group GL(n, F) where F is a non-archimedean local field*, Russian Math. Surveys 31:3
(1976), §2.35, for exactness of Jacquet functors.
