# The combined regular and elliptic ray comparison

`KPTraceCoverData.HasCombinedRayComparison` formulates a sufficient spectral
input for the fixed-central-character analogue of the argument of
Flicker–Kazhdan (1986), §28. Let $B$ be the two auxiliary places. For each
finite free set $T$ disjoint from $B$, require infinitely many choices of
moving place $w$ with the following property at every sufficiently small
compact open level satisfying the contraction condition.

Use the source and all near-spectrum members lifting outside
$T\cup B\cup\{w\}$. Require `HasKPFiniteSlices` for the places in $T\cup B$
with the normalized contracting tests at $w$. Require also the eventual
product identity `HasKPRestrictedRayComparison` for tests over regular
elliptic powers at $B$ and regular powers at $T$. The source is included in
the selection and gives the right-hand side of the identity.

`nearRay_of_combined` assumes the near-spectrum and model conditions, unitarity
of the full central character and ordinary discrete series at both auxiliary
places. It applies `HasKPRestrictedRayComparison.rows` with free interpolation
and the auxiliary indicator prescriptions. The row of the source selects only
lifts at the auxiliary places by `globalLift_iff_target_equiv`. For a member
satisfying the outside condition missed by this row, use the row of its own
auxiliary types. The source cannot occur in that row by symmetry of
equivalence. This gives `HasNearRayComparison`, the input of
`globalLift_of_nearRay`. Establishing the combined comparison, including the
finiteness requirement, remains a separate problem.
