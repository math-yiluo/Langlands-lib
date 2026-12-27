# Transfer of germ cancellation on common matching rows

This is a derivation of the Shalika formula corresponding to (3.7)
in §3 of James Arthur, *A stable trace formula III. Proof of the main
theorems*, pp. 34–37, for `individualDifference` of `LocalIndividualGerms`.
It starts from the paired source expansions of (3.3) and their
cancellation as in (3.4), pp. 29–31. The argument uses the factorization
of the endoscopic integral through transfer in `ComparisonInputs` to
derive the individual formula. It does not require a separate stable
weighted germ expansion.

`MatchingLevi` specifies an ambient norm chart, geometric compatibility of
the two norm charts with the Levi embeddings, and Galois stability of the
Levi chart. Its `points` are the common rows of `RegularDetection`.
Both norm relations must be strong and the auxiliary Levi point must be
regular in the auxiliary ambient group. `dense` uses `commonDensity`.
For such a row, `regular` shows that every source representative with
nonzero coefficient is regular in the ambient source group. Indeed, it
belongs to the matching locus by the finite coefficient formula, so its
image belongs to the ambient matching locus by `LeviMatching.Forward.classes`.

Let \(D\) be the auxiliary semisimple parameter and \(U\) its norm, with
`TransferParameters` for this norm map. `eventually_source` pulls a
neighbourhood of \(U\) back to a neighbourhood of \(D\) using continuity.
All terms of a matching row have this same norm parameter. Thus a germ
identity on the common regular source points holds simultaneously at
every term of every nearby common matching row. `transfer_regular`
sums this identity with the transfer coefficients, using `dualMap_eval`.

`exists_individual_germ` uses the hypotheses of
`exists_source_local_epsilon`, including earlier comparisons and earlier
germ identities, approach to the equisingular domain, and paired invariant
and endoscopic expansions. Take the negative transfer of the resulting
linear family of local tests. This sign comes from
`individualDifference_eq`. On the singular fibre the result follows by
support under transfer and `individualDifference_transfer`. For nearby
matching rows `individual_regular` uses the preceding finite sum and the
regular identity for tests satisfying `SourceTopTerms`.
`individual_shalika` then evaluates the same representative by the
ordinary stable Shalika projection. The result concerns one transfer
with the normalization of `AmbientTransfers.individual`. Identification
with a globally indexed stable weighted row is a separate hypothesis
for an application to (3.2′).
