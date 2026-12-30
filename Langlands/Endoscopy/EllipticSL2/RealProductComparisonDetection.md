# Detecting comparison of genuine and auxiliary expansions

`CompareOnImage` compares complex values on pure genuine tests with values on
pure auxiliary tests. Extend each evaluation linearly to finite formal sums,
and send the genuine sum to the auxiliary side by `comparePair`, leaving the
finite test unchanged. The comparison is required on sums satisfying
`LiftedInvariance` over the finite rows in the window \(W\). Invariance here
allows inversion at any subset of the selected real places and accounts for
the lift weights.

The base is a number field \(K\). The map \(r\) embeds a finite index set
\(I\) into its real places. Each selected image of \(d\) is a nonsquare.
The auxiliary multiplicative characters \(\rho_i\) on the extension units
are smooth as complex functions (`hρ`). In `compareOnImage_descend` both
evaluations come from pure torus tests. Comparison then means `AgreeOnImage`
on the torus. Indeed, comparison commutes with descent, and ascending gives
a section of descent, also on finite sums. `comparePair_ascendPair` and
`compare_descended_iff` record the corresponding identities for pure tests.

For the following criteria assume \(I\) nonempty, \(d\) a nonsquare in \(K\)
and \(W\) open.

* `compareOnImage_iff_orbital` permits arbitrary evaluations. It suffices
  and is necessary to compare on every genuine sum admitting a source sum
  with `OrbitalAgreement`. This uses `exists_genuineOrbitalAgreement_iff`
  with real unit parameters \(a,t\), Haar measures on the real special
  linear groups with their Borel structures and on the tori, representatives
  \(u_i\) outside the norm subgroups, and regular orbit measures compatible
  with these Haar measures. The chosen roots must project to the real
  samples. The regular row factors \(Q\) may be any complex units.
* `compareOnImage_iff_pureTransfer` concerns two `liftedExpansion`s. The
  regular lifts on each side must project to the real parts of their rows.
  The other lifts project to points \(z_{\pi(k)}\) and \(z_{\pi'(k')}\)
  in a common family. Their finite index sets, coefficient arrays, lifts,
  and regular row factors may all differ. For any \(a,t\) and Haar measures
  as above, comparison is equivalent to equality on the two transfers of
  each pure source test. Apply `liftedExpansion_eq` on each side, then
  `agreeOnImage_iff_transferredExpansion` and the descent identities. This
  step needs neither centrality nor distinctness of the points.
* For a finite injective family \(z\) with zero imaginary part in every
  coordinate, `compareOnImage_iff` gives the coefficient criterion.
  Multiply each regular coefficient by its row factor and lift weight,
  then sum over equal `traceRow` values (finite localization and real half
  traces). Multiply each central mass by its lift weight and sum over each
  fibre of its index map. Both resulting arrays must agree. This follows
  from `agreeOnImage_iff` after descent.
* If \(S\) contains a finite place, `compareOnImage_iff_all` gives equality
  on **every** pure genuine test after comparison. It uses
  `agreeOnImage_iff_eq` and cancellation of descent via its section.
  The coefficient criterion still applies when \(S\) is empty.

These are internal consequences of the transfer image and expansion results
for the real elliptic rank-one product model. They do not construct orbital
expansions for arbitrary distributions.
