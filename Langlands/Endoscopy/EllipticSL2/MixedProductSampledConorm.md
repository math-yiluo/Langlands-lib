# Central translates in a bounded family of mixed expansions

Let `f,g` be fixed families indexed by `X`. Use `P` and `Q` for the
corresponding finite sums of mixed tests, indexed by a pair consisting
of a family member and a positive twisted central translate. The shift
of the target uses the image of that same translate under `m.n`.

`Mixed.BoundedConorms` requires two orbital expansions at every linked
pair and choice of orbital data. Each expansion has one set of coefficients
valid on all of `X` and all translates. The coefficients on the two sides
can be different. They can also vary with the linked data. The same
finite sets `U,V` must bound the supports after summing over global
half-traces and finite trace tuples, respectively, in the senses of
`TraceSupport` and `TargetTraceSupport`. There is no calibration hypothesis
relating the two expansions.

Take finitely many real and finite places with nonsquare local parameters,
a nonempty set of selected real places, a globally nonsquare parameter,
an open window, and the normalization, real group Haar measure, torus
measure and singular orbit data of `MixedProductReferences`. Assume
`RegularAgreement` for `P,Q` at **every** index and translate.

`BoundedConorms.exists_selection` selects at most
\[
  |U| + |J|\,2^{|I|}\,|V|
\]
index and translate pairs. Here `J` indexes the real central tuples and `I`
indexes the real places. Matching at rational conorms on these selected
pairs (`MatchesSelected`) is equivalent to `OrbitalAverage.MatchesTranslates`
for every member of the family. Each selected comparison still quantifies
over all linked conorms, including singular ones.

The proof uses `exists_references` on the source sums alone, so one list
works for every allowed choice of orbital coefficients. For each linked
pair and orbital datum, `Samples.matchesTranslates_iff` rewrites the global
orbitals by the given expansions and applies `Samples.compare_iff`.
`Samples.averagedMatching` applies `OrbitalAverage.averaged` member by
member with its geometric inputs, twist hypotheses, elliptic measures and
test conditions. This reduction neither constructs the expansions nor
infers translated matching from a comparison at the identity alone.
