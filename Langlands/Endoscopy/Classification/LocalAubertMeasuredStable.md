# Measured comparison of the stable side under a change of twist

This is a geometric sufficient condition for the stable comparisons in
`LocalAubertStableDescent`. It concerns the principal matching of the two
factors used in passing from the tempered hypothesis to the co-tempered
ordered identity in AGIKMS §5.4 (pp. 102–103), with the transfer conventions
of §1.6 (pp. 21–22). The construction is internal. Existence of the group
charts and the character with the specified values is an explicit hypothesis.

## A single stable row

For an ordinary orbit \(z\) in a connected group \(H\), a locally constant
character \(\chi\) is constant on the conjugacy orbit of the representative.
`Orbit.weight_value` evaluates the integrands on quotient representatives
and takes this constant out of the discriminant-normalized integral. Thus
\[
 O_z(\chi f)=\chi(z)O_z(f).
\]
Here the character is evaluated on the group element itself.

`Row.StableChange` uses a topological group isomorphism \(e:H\to J\)
carrying the ambient Haar measure to the specified Haar measure. It pairs
the rational orbits in the two stable sums by a bijection. Each pair must
correspond in the sense of `Orbit.Corresponds`, including discriminants
and the calibration of centralizer measures. If \(c\chi(z)=1\) on all the
representatives of the first row, `Row.StableChange.evaluate` gives
\[
 R_{\rm st}(f)=c\, S_{\rm st}((\chi f)\circ e^{-1}).
\]
The proof reindexes the finite sum, transports each orbital integral by
`Orbit.Corresponds.value_eq` and cancels the character value against \(c\).
This direction of the weight uses the inverse of the row ratio in the
general linear comparison of `PrincipalOrbitTwist`.

## From point maps to projected generators

`PrincipalChart.StableCoordinates` identifies the restriction of the chart
target with a linear map on tests and gives a linear right inverse. For each
symmetry of the top datum, a point automorphism of the original connected
group realizes its action on classes of lifted tests by inverse pullback.

`TwistRows.StableOrbits` specifies the identification of the changed
connected group with the original one, the character, and `StableChange`
for each principal row after composing the identification with each point
automorphism. The scalar is the given `TwistRows.ratio` of that row.
`StableOrbits.transport` weights the changed test, pulls it to the original
group, then lifts it. For a symmetry, `StableOrbits.sample` lifts the
additional inverse pullback. The action law gives the required translated
class. The right inverse property and the row formula give its measured
comparison for every test.

When the symmetry group is finite, `StableOrbits.generators` uses these
representatives on indicators in `averagedGenerators`. It retains the local
projection and restriction symmetry hypotheses. The resulting generators
can be used for each side of `TwistProjection.ofIndicators`, where the
ordered chart comparison on the source coset and connected rectangles
is a separate input.
