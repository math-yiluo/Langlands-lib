# A common map on grades after a change of torus

These are formal consequences of the chart and grade constructions for
changing the torus and passing to a subgroup. They express the comparison
of finite data motivated by Waldspurger, *Changement de caractéristique et
intégrales orbitales pondérées*, §§1–3. All moves below act on actual Lie
vectors via the differential of the subgroup map followed by the inverse
adjoint action of a rational point. No orbital integral formula is used.

`Chart.onOrbit_rechart_iff` preserves the geometric toral orbit predicate.
The new expansion is conjugated by the change of chart, so one can absorb
this conjugator or its inverse into the witness for the orbit.

For `GradeEmbedding`, `lift` takes a lattice representative to its moved
image. The leading term law gives `reduce_lift`. Splitting according to
lattice membership then proves `pullback` for any complex grade test
extended by zero from the lattice. The lemma `restrict` composes such a
move from the changed ambient chart with inclusion from a subgroup chart.
It uses the lattice equivalence and zero extension formula for the leading
terms in `Chart.Coordinates.Restricts`.

`CommonFacets.Embeds` specifies a single injective grade map realized by
both moves. The lemma `Embeds.compare_iff` follows by applying `reduce_lift`
twice and cancelling this map. Thus two quotient classes correspond exactly
when their images correspond.

The last two results assume paired transporters in the specified subgroup
charts, matching ambient models and the prime and rank bounds.

* `CommonFacets.rechart` uses `FacetRechartStatement` and the descent,
  weight image, denominator and common model statements. The two changed
  ambient charts admit a common model. Conjugation preserves the word
  normalization and both subgroup restrictions. The new transport has
  character action differing from the original by a member of the subgroup
  Weyl group for each tame operator. The new grid denominator may change.
* `CommonFacets.across` assumes `FacetAcrossStatement`, a common model in
  the changed ambient charts and its restriction to the changed subgroup
  charts. For admissible positions at one depth, a rational move on the
  first side gives a pair of moves. Compose the shared grade equivalence
  from the changed ambient position to the original position with zero
  extension from the subgroup. The composite is injective and `restrict`
  realizes it on each side.
