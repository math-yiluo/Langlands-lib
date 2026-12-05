# Finite length of cuspidal inductions and transfer of socles and cosocles

This module collects two kinds of facts used when comparing products of segment
representations of the Kazhdan–Patterson covers `σ` of `GL_r(F)`:

* general facts about irreducible socles and cosocles of smooth complex
  representations of a topological group `G`;
* finite length and nontriviality of normalized inductions
  `kpNormalizedInduction σ D hn ε B` along a block shape `B`.

## Socles and cosocles

All representations here are `SmoothRep ℂ G`. For representations `A` and `B`,
`A.IsSubrepresentation B` means that some morphism `A ⟶ B` is injective, and
`A.IsQuotient B` means that some morphism `B ⟶ A` is surjective.

* `SmoothRep.isSubrepresentation_of_isIrreducibleSocle`: let `P` have finite
  length and irreducible socle `Z` (`IsIrreducibleSocle`). Let `Q` be a
  nontrivial representation with an injective morphism `Q ⟶ P`. Then `Z` embeds
  in `Q`. The proof gives `Q` finite length as a subrepresentation of `P`, and
  then applies `IsIrreducibleSocle.finiteLengthSubobjectEmbedding`.
* `SmoothRep.isQuotient_of_isIrreducibleHead` is the dual statement. Let `P`
  have finite length and irreducible cosocle `L` (`IsIrreducibleHead`), and let
  `Q` be a nontrivial quotient of `P`. Then `L` is a quotient of `Q`. Since `Q`
  has finite length, it has an irreducible quotient
  (`Classification.SegmentHeadSupport.exists_irreducible_quotient`). Composed
  with `P ⟶ Q`, this is an irreducible quotient of `P`, which is isomorphic to
  `L` by `IsIrreducibleHead.nonempty_equiv_of_quotient_of_surjective`.
* `SmoothRep.IsSubrepresentation.of_isIrreducibleSocle` and
  `SmoothRep.IsQuotient.of_isIrreducibleHead`: the irreducible socle of `P` is a
  subrepresentation of `P`, and the irreducible cosocle is a quotient of `P`.
* `SmoothRep.IsSubrepresentation.trans_iso` and `SmoothRep.IsQuotient.trans_iso`:
  being a subrepresentation, or a quotient, of `B` is preserved when `B` is
  replaced by an isomorphic representation.

## Normalized inductions

Let `σ` be a central two-cocycle on `GL_r(F)` with values in the `n`th roots of
unity, `D` local splitting data for its extension, and `B` a block shape of `r`.

* `kpNormalizedInduction_hasFiniteLength_of_quasicuspidal`: let `τ` be an
  irreducible genuine representation of the covered Levi subgroup of `B` that
  is quasicuspidal (`IsKPLeviQuasicuspidal`). Then its normalized induction has
  finite length. The proof passes to the standard Levi subgroup of the root
  subset of `B` through `kpNormalizedInductionShapeIso` and the equivalence
  `kpShapeLeviEquiv`. There, finite length is part of `kpLeviCuspidalTheory`,
  the finite length of parabolic induction from cuspidal data. It is then carried
  back by `FiniteLengthAssembly.finiteLength_comp_surjective_iff`.
* `kpNormalizedInduction_nontrivial`: for `0 < r`, the normalized induction of a
  nontrivial genuine representation of the covered Levi subgroup is nontrivial.
  This holds by `nontrivial_kpLeviInduction` for the corresponding standard
  Levi subgroup.
* `kpNormalizedInduction_hasFiniteLength_of_tensor`: let `τ` be a metaplectic
  tensor product (`IsGenuineMetaplecticTensorProduct`) of irreducible
  quasicuspidal genuine representations of the blocks. Then the normalized
  induction of `τ` has finite length. Such a `τ` is irreducible by definition,
  and quasicuspidal by `kpMetaplecticTensor_quasicuspidal`.

These are the finiteness and transfer facts behind Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, §7.1, where
`Z(Δ)_ω` and `L(Δ)_ω` are the socle and the cosocle of the finite-length
induced representation `Π(Δ)_ω` (Proposition 7.2).
