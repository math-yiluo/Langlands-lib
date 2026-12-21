# Measured rational orbits in principal coordinates

`OrbitChart` changes coordinates in `PrincipalCuts.Orbit` by a Haar preserving
continuous group isomorphism that intertwines the two twists. It uses the
Weil formula transported by `isCompatible_map_twistedOrbit`.

This is a construction for the row comparison of `SwapPrincipal`. Its input
is a measured orbit in a local group with a specified automorphism. The
group isomorphism takes the representative $δ$ to $e(δ)$, so it identifies
the stabilizers and the left quotients for the action
$x^{-1}δ θ(x)$. The receiving group is assumed second countable.

* `mapMeasure` takes the images of the centralizer Haar measure and the
  quotient measure under `twistedCentralizerEquiv` and
  `twistedOrbitQuotientEquiv`. The centralizer is closed since it is the
  image of the closed original centralizer under a homeomorphism.
* `push` keeps the positive discriminant multiplier. For the trivial
  character, `weightedOrbit` reduces on cosets to `twistedOrbitFunction`.
  The change of variables for the latter transfers integrability of the
  pullback of every Schwartz–Bruhat test. Injectivity of both maps on
  measures and of the point map gives `push_injective`, hence `embed`.
* `corresponds` compares the orbit with its image. `change` compares two
  images of the same orbit when the coordinate triangle commutes and its
  third side intertwines the twists. In `SameOrbit` take conjugator $1$.
  Both routes then map each centralizer element to the same element, so
  composition of measure pushforwards gives equal Haar measures. Evaluating
  this equality on a positive compact set proves `Calibrated`.

These results transport the multiplier supplied on the common orbit. They
make no assertion that it is the Weyl discriminant of a particular group.
