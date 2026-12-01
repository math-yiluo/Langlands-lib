# Inverse limits of short exact sequences with Mittag-Leffler kernel

This module proves `Langlands.Cohomology.MittagLefflerShortExactLimitStatement R`
(module `Langlands.Cohomology.InverseLimit.Statement`) for every ring `R` and at both
universe parameters of the statement:

> if `0 ⟶ A ⟶ B ⟶ C ⟶ 0` is a short exact sequence in the category of functors
> `ℕᵒᵖ ⥤ ModuleCat R` and the underlying inverse system of types of `A` satisfies Mathlib's
> `Functor.IsMittagLeffler`, then applying Mathlib's limit functor `lim` gives a short exact
> sequence `0 ⟶ lim A ⟶ lim B ⟶ lim C ⟶ 0` of `R`-modules.

EGA III.0, Proposition 13.2.2 (A. Grothendieck, *Éléments de géométrie algébrique III,
première partie*, Publ. Math. IHÉS 11 (1961), printed p. 66) gives short exactness of inverse
limits of systems of abelian groups indexed by a directed set with a countable cofinal subset,
when the kernel system is Mittag-Leffler. This module proves the specialization of that result
to towers of `R`-modules indexed by `ℕ`; the statement's Markdown records the source. The module
does not treat the other statements of `Langlands.Cohomology.InverseLimit.Statement`.

All declarations are in the namespace `Langlands.Cohomology.MittagLefflerLimit`; the theorem is
`Langlands.Cohomology.MittagLefflerLimit.mittagLefflerShortExactLimitStatement`.

## Library and Mathlib inputs

From the Library it uses `exists_mem_sections_of_surjective_map` (module
`Langlands.Cohomology.DivisibleSystem.HomSurjective`): for an inverse system of types indexed by
`ℕᵒᵖ` whose consecutive transition maps are surjective, every element of a stage is the value of
a section.

From Mathlib it uses `Types.isLimitEquivSections` and `Types.isLimitEquivSections_symm_apply`
with `isLimitOfPreserves` for the forgetful functor of `ModuleCat R` (limit elements as
compatible families), `Concrete.limit_ext`, `limMap_π`, `ShortComplex.ShortExact.map_of_exact`
for the evaluation functors (a short exact sequence of functors is short exact at every index),
`ShortComplex.ShortExact.moduleCat_injective_f`, `ShortComplex.ShortExact.moduleCat_surjective_g`,
`ShortComplex.moduleCat_exact_iff`, and the eventual-range construction of
`Mathlib.CategoryTheory.CofilteredSystem`: `Functor.toEventualRanges`,
`Functor.surjective_toEventualRanges`, `Functor.toEventualRanges_nonempty` and
`Functor.toEventualRangesSectionsEquiv`.

## Limit elements

`F : ℕᵒᵖ ⥤ ModuleCat R`.

- `limitMk F s`: the element of `limit F` corresponding to a section `s` of
  `F ⋙ forget (ModuleCat R)`, through `Types.isLimitEquivSections` applied to the image of the
  limit cone under the forgetful functor (which preserves limits).
- `limit_π_limitMk`: the projection `limit.π F j` sends `limitMk F s` to `s j`.
- `limitSection F x`: the section `j ↦ limit.π F j x` of an element `x` of `limit F`
  (compatibility is `limit.w`).

## The fibre system

For a natural transformation `g : B ⟶ C` of functors `ℕᵒᵖ ⥤ ModuleCat R` and a section `y` of
`C ⋙ forget (ModuleCat R)`:

- `fiber g y : ℕᵒᵖ ⥤ Type v` sends `n` to the fibre `{b ∈ B n | g_n b = y n}`; the transition maps
  are those of `B` restricted to the fibres (they preserve fibres by naturality of `g` and
  compatibility of `y`).
- `fiber_map_val`: the underlying element of the image of a fibre element is its image under the
  transition map of `B`.

## The proof

Let `S` be a short exact sequence of functors `ℕᵒᵖ ⥤ ModuleCat R`, with objects `S.X₁`, `S.X₂`,
`S.X₃` and maps `S.f`, `S.g`.

- `shortExact_app`, `injective_f_app`, `surjective_g_app`, `exists_f_app_eq`: at every index `n`
  the evaluated sequence is short exact, so `S.f.app n` is injective, `S.g.app n` is surjective and
  every element of the kernel of `S.g.app n` lies in the image of `S.f.app n`.
- `isMittagLeffler_fiber`: if `S.X₁ ⋙ forget` is Mittag-Leffler, so is `fiber S.g y` for every
  section `y` of `S.X₃ ⋙ forget`. Given `j`, take `f : i ⟶ j` witnessing the Mittag-Leffler
  condition of `S.X₁` at `j`. For any `g' : k ⟶ j` and fibre element `a` over `i`, choose (the
  index category being cofiltered) an index `m'` with maps to `k` and to `i` making the two
  composites to `j` equal, and a fibre element `b` over `m'` (surjectivity of `S.g.app m'`). The
  difference between `a` and the image of `b` lies in the kernel of `S.g.app i`, hence equals
  `S.f.app i α`; by the Mittag-Leffler condition the image of `α` in `S.X₁ j` is also the image of
  some `α'` from `m'`. Then `b + S.f.app m' α'` is a fibre element over `m'` whose image in the
  fibre over `j` equals the image of `a`. So the image of the fibre over `i` is contained in the
  image of the fibre over every `k`, which is the Mittag-Leffler condition with the same `i`.
  This is the translate argument of EGA's proof: the image of a fibre is a translate of the image
  of the kernel system.
- `exists_section_lift`: if `S.X₁ ⋙ forget` is Mittag-Leffler, every section `y` of
  `S.X₃ ⋙ forget` lifts to a section `b` of `S.X₂ ⋙ forget` with `S.g.app j (b j) = y j` for all
  `j`. The fibres are nonempty and the fibre system is Mittag-Leffler, so its restriction
  `toEventualRanges` to the eventual ranges has surjective transition maps and nonempty stages;
  `exists_mem_sections_of_surjective_map` gives a section of the restriction, and
  `toEventualRangesSectionsEquiv` turns it into a section of the fibre system, whose underlying
  elements form `b`. This is where the countability of the index set enters, as in EGA.
- `mittagLefflerShortExactLimitStatement`: the three conditions of short exactness after `lim`
  are checked on elements, using that `limit.π G j (lim.map α x) = α.app j (limit.π F j x)` and
  `Concrete.limit_ext` (two limit elements with equal projections are equal).
  - Injectivity of `lim.map S.f`: if `lim.map S.f x = 0`, every projection of `x` is sent to `0`
    by the injective map `S.f.app j`, so `x = 0`.
  - Exactness in the middle: if `lim.map S.g x = 0`, each projection of `x` is `S.f.app j (a j)`
    for a unique `a j`; uniqueness (injectivity of `S.f.app`) makes `a` a section, and
    `limitMk S.X₁ a` maps to `x`.
  - Surjectivity of `lim.map S.g`: for `y` in `lim S.X₃`, `exists_section_lift` applied to
    `limitSection S.X₃ y` gives a section `b` of `S.X₂ ⋙ forget`, and `limitMk S.X₂ b` maps to `y`.
