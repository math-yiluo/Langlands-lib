# Constant terms of a matching pair

`constantTerm` proves `ConstantTermStatement` from
`Langlands.Endoscopy.Transfer.ConstantTerm`. It is `constantTermOfMatching`
applied to `matching`, the proof of `MatchingStatement` in
`Langlands.Endoscopy.Transfer.MatchingProof`. `constantTermOfMatching` deduces
`ConstantTermStatement` from `MatchingStatement`. The latter converts the raw
matching condition to equality of normalized rows for the representatives in
each `LocalMatching`; the private lemma `normalized` records this conversion
for a single pair of tests.

## Evaluation of the target constant term

On the auxiliary side `restrictStable` applies `StableRestriction.evaluation`.
`auxiliaryOrbit` identifies the normalized integrals of individual orbits.
`stableClassRestriction` and `stableCovariance` permit summation on the induced
transversal. The resulting equality evaluates the actual target constant term
at any regular element that remains regular in the ambient group.

## The common-row identity

On the source side `SourceRestriction.descent` gives a linear map on orbital
quotients with the required evaluation property. Its value on a test is the
class of `sourceConstant` by the pointwise integral formula. For a common row,
`LeviMatching.Compatible.sourceRow` expresses each contributing ambient
evaluation as a linear combination of Levi evaluations and gives the induced
identity of coefficient vectors. The proof of `sumRow` composes these finite
linear combinations and evaluates them on the given test. Combining this
with ambient matching and `restrictStable` proves `commonRow`: on every common
row the stable orbital integral of the target constant term equals the
normalized matching sum `RelevantLevi.row` of the source constant term.

## Extension of matches and the weighted sum

Suppose a transfer of the source constant term exists. Its stable orbital
function agrees with that of the target constant term on the common rows.
Under the stated density and local constancy assumptions, continuity extends
the equality to every regular element (`classOf_dense`, using
`Continuous.ext_on`), so the target constant term is itself a transfer
(`extendMatch`). The converse uses this test as the witness. Linearity and
finite summation over `s.attach`, together with the normalized rows of each
lower matching, then give the formula for a weighted family of occurrences.

## Empty matching loci

Finally, when the ambient matching loci are empty, their transversals are
empty and the corresponding coefficient vectors are zero. The auxiliary
evaluation identity gives vanishing on the ambient regular rows (`emptyRow`).
The same density argument against the zero test gives the assertion in the
quotient.
