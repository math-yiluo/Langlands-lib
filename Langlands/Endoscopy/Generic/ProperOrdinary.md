# Proper endoscopic induction from ordinary comparison

`ProperOrdinaryStatement` is a conditional nonarchimedean form of
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Theorem D.1.2, p. 180. It makes the geometric
inputs in Appendix D.3, pp. 182–188, explicit.

Fix a nonarchimedean local field of characteristic zero and a locally
compact, Hausdorff, totally disconnected, σ-compact nonarchimedean group.
Use its Borel structure and a regular right-invariant Haar measure. Take
a Whittaker datum, a parameter whose dual group is algebraic in its
matrix realization, a finite component group and a smooth packet with
its pairing. Assume the packet
has more than one member. The family `ProperPackets` covers every proper
factorization up to equality of the image in the ambient L-group.

Assume `OrbitalHoweStatement` and `OrbitalBoundStatement`. For each proper
centralizer element and each realization in the given family require
the character identity `ECR2`, the generic packet assertion for every
Whittaker datum on the lower group (`LowerStrong`), and the following
local information in `EndoscopicPacket.OrdinaryInput`.

* The lower group is nonarchimedean and σ-compact, with regular
  right-invariant Haar measure. Use character germ models of the two
  packets with a common additive character and continuous actions commuting
  with scalars. Use a Whittaker datum for each regular target orbit.
* Take a Lie datum homogeneous under square scaling, an ordinary context
  carrying roots, ordinary geometry, compatible kernels, the ordinary
  comparison and the target identity comparison. Identify the two Lie
  spaces with the germ spaces by continuous linear isometries of the forms.
  The self-dual measures push forward to the germ measures. The weighted
  row distributions agree with the ordinary orbital sums on pullbacks.
* Regular orbit dimensions agree with the two germ dimensions and
  their codimensions coincide. The invariant fibers and the Whittaker
  lattices satisfy `OrbitFiber` and `Lattices`, the latter at the given
  source orbit and every target orbit. Require `OrbitalNeighborhoods`
  for the actual group matching relation and the germ charts.
* Use Weil data satisfying the Kottwitz identities and an orbit pairing
  equal to one at the distinguished source orbit. On one row take
  regular slices for a contracting square ray with dilation radius of
  norm less than one. The source coefficients are the pairing times
  $\Delta_{\mathrm w}/\Delta_{\mathrm{opp}}$, including the change of
  splitting. All target coefficients are one.

Then exactly one member of the given packet admits a Whittaker functional
for the given datum and its pairing is identically one. This reduction
does not establish the local input or the two orbital estimates for a
particular group. It imposes no product presentation on the lower group.
