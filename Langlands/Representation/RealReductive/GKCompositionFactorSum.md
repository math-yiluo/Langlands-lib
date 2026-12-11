# Sums over the composition factors of `(𝔤_ℂ, K)`-modules

Module: `Langlands.Representation.RealReductive.GKCompositionFactorSum`, namespace
`Langlands.RealReductive` (the lattice and series constructions are in
`Langlands.RealReductive.GKModule`).

This internal module supports the proof of the third assertion of
`Langlands.RealReductive.TraceAdditivityStatement`. Let `τ` be a function on `(𝔤_ℂ, K)`-modules
(`GKModule R`) with values in an additive commutative group `A`, constant on equivalence classes
(`GKModule.IsEquivalent`). For a composition series `s` of the lattice of jointly stable subspaces
of a module `X`, the module sums `τ` over the subquotients `s (i+1) / s i`. By the Jordan–Hölder
theorem this sum depends only on the ends of the series. It is additive along short exact
sequences. So it defines an additive map on the Grothendieck group of finite-length
Harish-Chandra modules (`grothendieckGroup R`, module
`Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup`). The argument is
the standard Jordan–Hölder argument for modules of finite length, applied to the lattice of
`(𝔤_ℂ, K)`-submodules. The Jordan–Hölder theorem itself is Mathlib's
`CompositionSeries.jordan_holder` (file `Mathlib/Order/JordanHolder.lean`), for a lattice with
a `JordanHolderLattice` structure.

## Declarations

Order theory (namespace `Langlands.RealReductive`):

Let `f : α → β` and `g : β → α` be monotone maps between partial orders with `g (f a) = a` for
all `a`.

- `covBy_of_map_covBy f g hf hg hgf hab`: `f a ⋖ f b` implies `a ⋖ b`.
- `covBy_map_of_leftInverse f g hf hg hgf hab hfg`: `a ⋖ b` implies `f a ⋖ f b`, provided every
  `c` with `f a < c < f b` satisfies `f (g c) = c`.

Equivalence (namespace `GKModule`):

- `isEquivalent_refl X`, `IsEquivalent.symm`, `IsEquivalent.trans`: `IsEquivalent` (existence
  of a linear isomorphism intertwining the actions of `K` and `𝔤_ℂ`) is an equivalence relation,
  across universe levels of the carriers.
- `isEquivalent_quotientOf S hS F hF hsurj hker`: a surjective intertwiner `F : M → N` with
  kernel `S` identifies `M / S` with `N`.

Subquotients:

- `StableLattice X`: the lattice `GKStableSubspaces X.compactAction X.lieAction` of jointly
  stable subspaces (module `Langlands.Representation.Archimedean.GKCompositionSeries`).
- `subquotient X a b`: the module `b / (a ⊓ b)`. `isGKSubmodule_comap X a b` says that `a ⊓ b`,
  as a subspace of `b`, is stable.
- `isEquivalent_subquotient F hF a b c d hbd hsurj hker`: an intertwiner `F : M → N` with
  `F b ⊆ d`, `d ⊆ F b + c`, and, for `x ∈ b`, `F x ∈ c` exactly when `x ∈ a`, induces an
  equivalence `b / (a ⊓ b) ≅ d / (c ⊓ d)`.

Transport along an intertwiner `F : M → N`:

- `stableMap F hF a` and `stableComap F hF b`: image and preimage of stable subspaces, with
  `stableMap_val`, `stableComap_val`, monotonicity, and the inverse laws
  `stableComap_stableMap` (for injective `F`), `stableMap_stableComap` (for `b` in the range of
  `F`), `stableMap_stableComap_of_surjective`, `stableComap_stableMap_of_le` (for `a` containing
  the kernel).
- `seriesMap F hF hinj s`: a composition series of `M` pushed forward along an injective `F`.
- `seriesComap F hF hinj t ht`: a composition series of `N` inside the range of an injective `F`,
  pulled back to `M`.
- `seriesComapOfSurjective F hF hsurj t`: a composition series of `N` pulled back along a
  surjective `F`.

In each case the steps stay covering relations by `covBy_map_of_leftInverse` and
`covBy_of_map_covBy`.

Sums over composition factors:

- `factorSum τ X s = ∑ i : Fin s.length, τ (X.subquotient (s i.castSucc) (s i.succ))`.
- `eq_of_iso τ hτ X h`: `τ` agrees on the subquotients of two intervals related by
  `JordanHolderLattice.Iso`. This is the second isomorphism theorem `b / (a ⊓ b) ≅ (a ⊔ b) / a`,
  from `isEquivalent_subquotient` with `F` the identity.
- `factorSum_eq τ hτ X s t hh hl` (Jordan–Hölder): two composition series with the same head
  and last term have the same factor sum. Proof: Mathlib's `CompositionSeries.jordan_holder`
  gives a bijection of the steps matching `Iso`-related intervals; then `eq_of_iso` applies.
- `factorSum_smash`: the factor sum of two series joined end to end (`RelSeries.smash`) is the
  sum of their factor sums.
- `factorSum_seriesMap`, `factorSum_seriesComap`, `factorSum_seriesComapOfSurjective`:
  transport along an intertwiner does not change the factor sum. Each factor of the transported
  series is equivalent to the matching factor of the original series, by
  `isEquivalent_subquotient`.
- `exists_addMonoidHom_factorSum τ hτ`: there is an additive map
  `Θ : grothendieckGroup R →+ A` such that, for every finite-length Harish-Chandra module `X`
  and every composition series `s` of `StableLattice X.val` from `⊥` to `⊤`,
  `Θ (grothendieckGroup.ofObject R X) = factorSum τ X.val s`.

## Proof of `exists_addMonoidHom_factorSum`

1. Every finite-length Harish-Chandra module has a composition series from `⊥` to `⊤`
   (`gkCompositionSeries`). Let `θ X` be the factor sum of a chosen one. By `factorSum_eq`,
   `θ X` equals the factor sum of any such series.
2. Equivalent modules: an equivalence `e : X ≅ Y` maps a series of `X` to one of `Y` from `⊥`
   to `⊤` (`seriesMap`) with the same factor sum, so `θ X = θ Y`. Hence `θ` descends to the
   isomorphism classes `HarishChandraIsoClass R` (`Quotient.lift`).
3. Short exact sequences `0 → X → Y → Z → 0` (`GKModule.IsShortExact f g`): the image under `f`
   of a series of `X` ends at `range f = ker g`. The preimage under `g` of a series of `Z` starts
   there. Joining the two gives a series of `Y` from `⊥` to `⊤`. By `factorSum_smash` and the
   transport lemmas, `θ Y = θ X + θ Z`.
4. The extension `VirtualRepresentation.extend` of `θ` to the free abelian group on isomorphism
   classes therefore kills the relations `grothendieckRelations R`, and `Submodule.liftQ` gives
   `Θ`. It sends the class of `X` to `θ X`, which equals the factor sum of any series by step 1.
