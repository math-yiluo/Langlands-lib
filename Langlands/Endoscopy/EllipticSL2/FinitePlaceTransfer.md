# Finite-place transfer in norm-one coordinates

`FiniteSheets.Normalization F d` packages a nontrivial additive character,
a nonzero scale and two Haar measures on the Borel spaces of
\(\mathrm{SL}_2(F)\) and the norm-one torus. Here \(F\) is a finite
extension of \(\mathbb Q_p\) with its canonical topology.
`Normalization.ofCharacter` takes the chosen Haar measures `Measure.haar`
on both groups when \(d\) is nonsquare.

For \(d\) nonsquare, `Normalization.transfer` applies `padicTransfer` with
these data to a Schwartz–Bruhat test on the group. Its output is a
Schwartz–Bruhat test on the torus invariant under inversion.
`Normalization.exists_orbits` applies `exists_padicTransfer` to obtain a
representative outside the norm subgroup and compatible regular orbital
measures. For these measures the transfer identity is equivalent to
equality with the operator output. The absolute value is residue
normalized and the scalar is `padicLambda` for the chosen character.

`evenPart` takes the mean of a test and its pullback by inversion. Local
constancy follows from continuity of inversion, and the elliptic torus is
compact. `Normalization.exists_evenSource` chooses a map on **all** torus
tests whose transfer is this mean. All its outputs have the same regular
stable elliptic integrals as a prescribed group test, in the sense of
`SameEllipticIntegrals`. The proof specializes `padicTransfer_prescribe`
to one quadratic extension and uses choice. No linearity of the chosen
map is asserted.

`coords_embedding` uses the first row of the torus matrix embedding to
prove continuity of the two norm-one coordinates. Compactness and
injectivity give a topological embedding. Thus coordinate convergence
suffices for convergence of test values (`tendsto_eval`).
`tendsto_eval_atPlace` specializes this to \(F=K_v\) and the image of
\(d\in K\) at a finite place where that image is nonsquare. It uses
`CompletionPadic.completion_topology_eq` to pass from the completion
topology of the coordinates to the canonical local topology.

These are internal consequences of `PadicTransfer`, `PadicSimultaneous`,
`CentralizerTopology`, `CayleyCoordinates` and `Global.CompletionPadic`.
