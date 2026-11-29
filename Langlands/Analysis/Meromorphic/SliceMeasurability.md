# Measurable slices of scalar meromorphic continuations

`Langlands.Analysis.Meromorphic.ScalarMeromorphicSliceMeasurabilityStatement`
concerns functions \(f_y\) on \(\mathbb C^n\) indexed by a measurable space
\(Y\). Each \(f_y\) is meromorphic with the same open dense holomorphy
domain \(U\). If \(y\mapsto f_y(z)\) is measurable for every \(z\) in a
nonempty open set \(O\), then \(y\mapsto f_y(t)\) is measurable for every
\(t\in U\). The proof uses the values on \(O\cap U\).

## Provenance

The local holomorphic numerator and denominator data are those in
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), §3.1, printed p. 192 (PDF p. 6). The Lean
statement is a consequence of this definition, scalar meromorphic
uniqueness, and the Lusin separation theorem as formalized in
`MeasureTheory.AnalyticSet.measurablySeparable`. The registered source is
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published` with
SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.

## Lean proof

For an open set \(V\subseteq\mathbb C^n\), the space of scalar holomorphic
maps on \(V\) is a closed subspace of \(C(V,\mathbb C)\) in the compact-open
topology. The proof of closedness uses the one-variable locally uniform
limit theorem and induction on \(n\). On product neighborhoods, the
induction hypothesis and the one-variable theorem give separate
holomorphy, and `differentiableOn_prod_of_separately` gives joint
holomorphy. Local compactness and second countability of the open
domain give a countably generated uniformity and a second countable
topology on the continuous-map space. The compact-convergence uniformity
is complete, so the holomorphic-map subspace is Polish.

Choose a countable basis of balls with centers in a countable dense
subset and positive rational radii. A code records a holomorphic
function on \(U\) and, for each ball, a flag and a holomorphic denominator
and numerator. For every flagged ball the denominator is nonzero
somewhere and its product with the function on \(U\) equals the
numerator on the overlap. The flagged balls must cover the parameter
space. Testing for a finite flagged subcover of each closed ball of
integer radius expresses the covering requirement as a countable Borel
condition. The denominator condition is open and the product identity
is closed by continuity of evaluation. Together these conditions
give a Borel set of valid codes in a Polish space.

Every meromorphic function has a valid code. Its local data restrict to
basis balls, and the scalar identity theorem ensures that a denominator
which is nonzero somewhere on the original connected open neighborhood
remains nonzero somewhere on the smaller ball. Conversely, the local
identities and the covering condition of a valid code give
`IsMeromorphicOn` for its function on \(U\).

Take a countable dense set in \(O\cap U\), and map a code to its family of
evaluations there. Equality of these evaluations for two valid codes
gives equality on \(O\cap U\) by continuity, and then equality on \(U\)
by `IsMeromorphicOn.eqOn_of_eqOn_open`. For a Borel set \(A\subseteq\mathbb C\)
and \(t\in U\), the codes with value at \(t\) in \(A\) and those with
value outside \(A\) therefore have disjoint analytic images under the
evaluation map. Lusin separation gives a Borel set of evaluation
families containing the first image and disjoint from the second. Its
preimage under the measurable map sending \(y\) to the countable
evaluations of \(f_y\) is exactly \(\{y:f_y(t)\in A\}\).
