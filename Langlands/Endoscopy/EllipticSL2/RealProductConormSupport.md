# Support of central masses under reindexing

Let \(W\) be a window in the finite coordinates for a number field \(K\)
and parameter \(d\). A family \(C\) assigns to each \(j\in J\) a finitely
supported complex mass on `LocalRow d W`. For a map \(\pi:H\to J\),
`HasCentralSupport π C` means that \(C_j\) vanishes outside the image of
\(\pi\). This concerns the mass after all contributions at \(j\) have been
added, so it allows cancellation.

For finite \(H\), `exists_gather_iff` identifies this condition with the
existence of \(c\) such that \(C_j=\sum_{\pi(k)=j}c_k\). An empty fibre
forces zero. In each nonempty fibre the proof puts the full mass on one
chosen representative and zero on the rest. This also handles empty index
sets.

For the real product model let \(I\) index finitely many distinct real
places at which \(d\) is nonsquare. Suppose \(J,H,H'\) are finite and
\(z_j\) are central torus tuples, with zero imaginary parts.
`torusExpansion_exists_iff` assumes \(I\) nonempty, \(W\) open and \(z\)
injective. It characterizes when a given torus expansion with index map
\(\pi\) has an equal expansion with index map \(\pi':H'\to J\).
Precisely the nonzero gathered masses need representatives under
\(\pi'\). Apply `torusExpansion_eq_iff` to recover the regular coefficients
and the gathered masses, then use `exists_gather_iff`.

`TorusConorms.of_range_subset` transports a given uniform orbital expansion
when the image of \(\pi'\) contains that of \(\pi\). It uses the same
central orbit measures, real unit parameters, Haar measures on the real
special linear groups with their Borel structures, and measures on the
tori. For each linked pair and orbital datum the proof reindexes the
central masses once for all corresponding translates. The source expansion
is unchanged. `calibratedOrbits_iff` preserves calibration and
`torusExpansion_collect` preserves the entire target evaluation.
`torusConorms_iff_of_range_eq` applies this in both directions. Neither
transport result requires injectivity of \(z\), openness of the window,
or nonemptiness of \(I\).

These are internal consequences of the finite sum formulas in
`RealProductTorusExpansion` and `RealProductTorusMatching`. They do not
establish existence of an initial orbital decomposition.
