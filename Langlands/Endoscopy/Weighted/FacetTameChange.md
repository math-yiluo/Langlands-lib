# Changing the torus for common Lie grades with tame reductions

These are formal consequences of the chart and grade constructions for
changing the torus and passing to a subgroup. They express the comparison
of finite data motivated by Waldspurger, *Changement de caractéristique et
intégrales orbitales pondérées*, §§1–3. All moves below act on actual Lie
vectors via the differential of the subgroup map followed by the inverse
adjoint action of a rational point. No orbital integral formula is used.

[FacetChange](FacetChange.md) supplies `Chart.onOrbit_rechart_iff` and
the maps and comparison lemmas for `GradeEmbedding`.

`TameCommonFacets.Embeds` specifies a single injective grade map realized by
both moves. The lemma `Embeds.compare_iff` follows by applying `reduce_lift`
twice and cancelling this map. Thus two quotient classes correspond exactly
when their images correspond.

The last two results assume paired transporters in the specified subgroup
charts, matching ambient models and the prime and rank bounds.

* `TameCommonFacets.rechart` uses `FacetRechartStatement` and the descent,
  weight image and denominator statements together with `TameCommonModelStatement`.
  The two changed ambient charts admit common grades at all fixed positions
  and full reductions at those with tame root values. Conjugation preserves the word
  normalization and both subgroup restrictions. The new transport has
  character action differing from the original by a member of the subgroup
  Weyl group for each tame operator. The new grid denominator may change.
* `TameCommonFacets.across` assumes `FacetAcrossStatement`, a common model in
  the changed ambient charts and its restriction to the changed subgroup
  charts. For admissible positions at one depth, a rational move on the
  first side gives a pair of moves. Compose the shared grade equivalence
  from the changed ambient position to the original position with zero
  extension from the subgroup. The composite is injective and `restrict`
  realizes it on each side.
