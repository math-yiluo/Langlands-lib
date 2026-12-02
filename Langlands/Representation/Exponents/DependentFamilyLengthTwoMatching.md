# Matching composition factors through exact functors with varying target groups

Module `Langlands.Representation.Exponents.DependentFamilyLengthTwoMatching`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

This module restates the counting argument of the module
`Langlands.Representation.Exponents.ExactFamilyLengthTwoMatching` for a finite family of
exact functors whose **target group depends on the index**. The fixed-target version measures a
representation by `familyLength J A = ∑ i, repLength ((J i).obj A).representation` for
functors `J i : SmoothRep G ⥤ SmoothRep H` into one group `H`. Normalized Jacquet functors
`r^L_J` along the standard parabolics of a fixed rank land in different Levi subgroups
`M_J`, so the comparison of composition factors by Jacquet modules needs the dependent
version. The counting function is the function `l'` of Bernstein–Zelevinsky 1977, §2.14 (2),
the sum of the lengths of Jacquet modules along a family of Levi subgroups, and the main
theorem is the algebraic step of §2.16 (1) of that paper, as in the fixed-target module.

## Source

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic
  groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472, §2.14 (2) and §2.16 (1), printed
  pp. 449–450 (PDF pp. 10–11), `bernstein-zelevinsky-1977-induced-i`.

No statement of the source is assumed; the results are proved here, and the final step uses
the Library's `LengthTwo.lengthTwoFactorMatchingCriterion` (module
`Langlands.Representation.Filtration.LengthTwoMatching`).

## Setting

`G` is a topological group (`Type uG`), `ι` a finite type, `H : ι → Type uH` a family of
topological groups, and `J : ∀ i, SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ (H i)` a
family of functors. Exactness of a member is the Library's
`Derivative.Mirabolic.MapsShortExactIntertwiners`.

`dependentFamilyLength J A : ℕ∞` is `∑ i, repLength ((J i).obj A).representation`, with the
Library's module-length function `repLength`.

## Results

- `dependentFamilyLength_congr`: invariance under isomorphism.
- `dependentFamilyLength_eq_add`: additivity along a short exact sequence of smooth
  representations when every `J i` is exact (`repLength_eq_add_of_exact` index by index).
- `one_le_dependentFamilyLength`: if every irreducible subquotient of a nonzero `Y` has a
  nonzero image under some `J i`, then `1 ≤ dependentFamilyLength J Y`. The irreducible
  subquotient is the Library's `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`,
  exact functors preserve subquotients (`ExactSmoothTransport.map_isSubquotient`), and
  `nontrivial_of_isSubquotient` from the fixed-target module gives a nonzero image of `Y`.
- `dependentFamilyLength_eq_sub_add_quotient`, `dependentFamilyLength_subrepresentation_top`,
  `dependentFamilyLength_subrepresentation_bot`, `dependentFamilyLength_subrepresentation_le`:
  the behaviour on invariant subspaces of a representation `π`.
- `dependentFamilyLength_subrepresentation_lt`: if the family detects every irreducible
  subquotient of `π` and `dependentFamilyLength J π` is finite, then total length is strictly
  monotone on the invariant subspaces of `π`. For `S < T`, the quotient of `T` by the
  preimage of `S` is a nonzero subquotient of `π` (`smoothSubquotientTransitivity` for its own
  subquotients) and adds at least one.
- `haveSameJordanHolderFactors_of_dependentFamilyLength_le_two`: let `π`, `π'` be smooth
  representations of `G` whose irreducible subquotients are all detected by the family, with
  `dependentFamilyLength J π ≤ 2` and `dependentFamilyLength J π' ≤ 2`, and let
  `A : π → π'` and `A' : π' → π` be nonzero intertwiners. Assume that `A` can be nonzero on an
  invariant subspace `S ⊆ π` with `dependentFamilyLength J S = 1` only if `π` and `π'` are
  equivalent, and likewise for `A'`. Then
  `HaveSameJordanHolderFactors (SmoothRep.toRep.obj π) (SmoothRep.toRep.obj π')`.

## Proof of the main result

The proof is that of `haveSameJordanHolderFactors_of_familyLength_le_two`, read index by
index. The counts `μ S` and `ν S'` handed to `LengthTwo.lengthTwoFactorMatchingCriterion` are
the natural numbers underlying the total lengths of the invariant subspaces `S ⊆ π` and
`S' ⊆ π'`; they are finite because they are bounded by `dependentFamilyLength J π ≤ 2` and
`dependentFamilyLength J π' ≤ 2`. Strict monotonicity, vanishing at `⊥` and the bound at `⊤`
are the lemmas above. The additivity `μ ⊤ = μ (ker A) + ν (range A)` is the short exact
sequence `ker A → π → range A`, whose second map is the corestriction of `A` onto its range
(`LinearMap.rangeRestrict`, `LinearMap.ker_rangeRestrict`); likewise for `A'`. The two
remaining hypotheses of the criterion are the supplied ones.
