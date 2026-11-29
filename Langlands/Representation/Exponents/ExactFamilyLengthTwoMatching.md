# Matching composition factors through a detecting family of exact functors

This module supports the implication (i) ⇒ (iii) of the Theorem of Renard 2026, VI.5.4,
in its maximal-Levi case (printed pp.174–175 / PDF pp.180–181). It packages Renard's
counting function `l'(τ) = ∑ l(r_Q τ)` for a general finite family of exact functors and
feeds it to the published `LengthTwo.lengthTwoFactorMatchingCriterion` (the algebraic step
of Bernstein–Zelevinsky 1977, §2.16(1), module `Filtration/LengthTwoMatching`). No
statement of the source is assumed.

## Setting

`G` and `H` are topological groups and `J : ι → SmoothRep.{0, uG, uV} ℂ G ⥤
SmoothRep.{0, uH, uV} ℂ H` is a finite family (`[Fintype ι]`) of functors. Exactness is
the published `Derivative.Mirabolic.MapsShortExactIntertwiners` for every member.

`familyLength J A` is `∑ i, repLength ((J i).obj A).representation` in `ℕ∞`, with the
published module-length function `repLength`.

## Results

- `familyLength_congr`: invariance under isomorphism (`repLength_congr`).
- `familyLength_eq_add`: additivity along an actual short exact sequence of smooth
  representations, from exactness of each functor and `repLength_eq_add_of_exact`.
- `subsingleton_obj_of_subsingleton`: an exact functor sends a zero representation to a
  zero representation (apply exactness to the sequence `A → A → A` of identities).
- `nontrivial_of_isSubquotient`, `one_le_familyLength`: if every irreducible subquotient
  of a nonzero `Y` has a nonzero image under some `J i`, then `1 ≤ familyLength J Y`. The
  irreducible subquotient comes from the published
  `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`, and exactness preserves
  subquotients (`ExactSmoothTransport.map_isSubquotient`).
- `familyLength_eq_sub_add_quotient`, `familyLength_subrepresentation_top`,
  `familyLength_subrepresentation_bot`, `familyLength_subrepresentation_le`: the
  behaviour on actual invariant subspaces.
- `familyLength_subrepresentation_lt`: if the family detects every irreducible
  subquotient of `π` and `familyLength J π` is finite, total length is strictly monotone
  on invariant subspaces of `π`. For `S < T` the quotient of `T` by the preimage of `S`
  is a nonzero actual subquotient of `π` (`smoothSubquotientTransitivity` for its own
  subquotients), so it adds at least one.
- `haveSameJordanHolderFactors_of_familyLength_le_two`: let `π`, `π'` be detected by the
  family, with `familyLength ≤ 2`, nonzero intertwiners `A : π → π'` and `A' : π' → π`, and
  assume that `A` (respectively `A'`) can be nonzero on an invariant subspace of total
  length one only if `π` and `π'` are equivalent. Then
  `HaveSameJordanHolderFactors (toRep π) (toRep π')`.

## Proof of the main result

The counts `μ S`, `ν S'` of the published criterion are the natural numbers underlying
the total lengths of the invariant subspaces `S ⊆ π`, `S' ⊆ π'`. They are bounded by
`familyLength J π` and `familyLength J π'`, respectively, both at most two. Strict
monotonicity, vanishing at `⊥` and the bound at `⊤` come from the lemmas above.
The additivity `μ ⊤ = μ (ker A) + ν (range A)` is the
short exact sequence `ker A → π → range A`, where the second map is the corestriction of
`A` onto its range (`LinearMap.rangeRestrict`, `LinearMap.ker_rangeRestrict`); similarly
for `A'`. The remaining two hypotheses of the criterion are the supplied ones.
