# Proper endoscopic induction in rational group charts

`ProperChartsStatement` is a conditional reduction of the nonarchimedean
case of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, Theorem D.1.2, p. 180. It separates the ordinary
transfer calculations in Appendix D.3, pp. 182–187, from the choice of
coordinates used for the character germs.

Fix a nonarchimedean local field of characteristic zero. Use a Hausdorff,
locally compact, totally disconnected, σ-compact nonarchimedean group
with its Borel structure and a regular right-invariant Haar measure.
Fix a Whittaker datum, a tempered parameter with algebraic dual group in
its matrix realization, a finite group of components and a smooth packet
with its pairing. Assume that the packet has more than one member and
that `OrbitalHoweStatement` and `OrbitalBoundStatement` hold.

For each proper centralizer element and **each** realization in the
covering family `ProperPackets`, require `ECR2`, the generic packet
assertion for every lower Whittaker datum (`LowerStrong`) and
`EndoscopicPacket.ChartInput`. The last condition consists of the
following data and hypotheses.

* Use a σ-compact nonarchimedean lower group with regular right-invariant
  Haar measure. Choose two germ models for a common additive character.
  Their group actions are continuous and commute with scalar multiplication.
  Require `OrbitFiber` on both sides and `Lattices` at the distinguished
  source orbit and at every lower regular orbit, using the given source
  datum and a choice of lower datum at each such orbit.
* Take compatible kernels in an ordinary context carrying roots, ordinary
  geometry, square homogeneity, ordinary comparison and the lower identity
  comparison. Regular orbit dimensions agree with the germ dimensions,
  with a common codimension on the two sides.
* Identify the rational groups with the packet groups by topological
  group isomorphisms, and their Lie spaces with the germ spaces by
  continuous linear equivalences. These preserve the group measures,
  Lie measures, forms, actions, chart domains and chart values.
* On the rational groups take conjugacy charts and two normalized transfer
  data with the same index set. Matching means equality of their ordinary
  sums on the pulled back tests at every index. A common invariant gives
  the value on every conjugate in each indexed family. Its two realizations
  on the groups are continuous at the identities and agree there. For each
  index whose value lies in a fixed neighborhood of that common value,
  the two fibers are represented by a common ordinary Lie row as specified
  by `ChartRows.Fiber`.
* Require the Kottwitz identities for the Weil data. On one ordinary row
  take regular slices along a contracting square ray with dilation radius
  of norm less than one. The source coefficients are the orbit pairing
  times $\Delta_{\mathrm w}/\Delta_{\mathrm{opp}}$, with orbit pairing
  one at the distinguished orbit. The lower coefficients are all one.
  Here `germIn` expresses the regular and lower distributions on the
  rational Lie space by composing with pullback along the inverse
  coordinate map, retaining the original coefficients and dimensions.

Then exactly one packet member has a nonzero Whittaker functional for
the given datum, and its packet pairing is identically one. This reduction
leaves the two estimates and the construction of the indicated data for
particular groups as hypotheses.
