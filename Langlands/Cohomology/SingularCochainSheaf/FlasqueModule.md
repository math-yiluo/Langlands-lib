# Flasque sheaves of modules have no higher ordinary cohomology

For a topological space `X` and a commutative ring `R`, this module proves facts about flasque
sheaves of `R`-modules (sheaves whose restriction maps are surjective, Mathlib's
`TopCat.Sheaf.IsFlasque`) in `TopCat.Sheaf (ModuleCat R) X`.

- `sections_exact_of_left_exact`: for an exact sequence `F₁ ⟶ F₂ ⟶ F₃` of module sheaves with
  injective first map, a section of `F₂` over an open set that maps to zero in `F₃` comes from a
  section of `F₁`. Sections over a fixed open set form a left exact functor.
- `epi_of_shortExact`: in a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₁` flasque, the
  map of sections `F₂(U) ⟶ F₃(U)` is surjective for every open `U`. The proof applies Zorn's
  lemma to partial lifts on open subsets of `U` (`Under`, `chains_bounded`). A maximal partial
  lift is extended near any further point using a local lift and the flasqueness of `F₁` to
  correct the difference, so the maximal lift is defined on all of `U`.
- `of_shortExact_of_isFlasque₁₂`: if the first two terms of a short exact sequence are flasque,
  so is the third.
- `isZero_ordinaryCohomology_succ_of_isFlasque`: a flasque module sheaf has zero ordinary
  cohomology (`TopologicalDerivedSections.ordinaryCohomology`) in every positive degree. The
  proof is dimension shifting along the chosen embedding `F ⟶ I` into an injective sheaf.
  Injective module sheaves are flasque (the Library's `CompactSoft.isFlasque_of_injective`). So
  the cokernel is flasque, global sections of `I` surject onto those of the cokernel, and the
  connecting maps of the Library's long exact sequence of right derived functors
  (`DerivedPlus.rightDerivedδ`) give the vanishing degree by degree.

The first four results are the module-sheaf versions of the corresponding results for sheaves of
abelian groups in Mathlib (`Mathlib/Topology/Sheaves/AddCommGrpCat.lean`,
`Mathlib/Topology/Sheaves/Flasque.lean`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), whose
proofs they adapt; the Lean file records the attribution and licence. The last result is the
classical acyclicity of flasque sheaves, proved here for the ordinary cohomology of module sheaves
defined in `Langlands.Cohomology.TopologicalDerivedSections`.
