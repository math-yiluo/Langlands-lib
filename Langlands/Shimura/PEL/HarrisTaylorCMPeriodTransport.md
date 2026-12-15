# Specializing the away Weil frame

`InitialPolarization.RegularAway` uses `AwayWeilHom0Frame` for a rational
field action and the regular representation, with the given integral
polarization viewed as a rational homomorphism.

* `regularAwayPull` identifies the frames on the base change with those on the
  original model at the composed point. The map on Tate modules is the
  algebra-linear base change comparison. The Tate twist depends only on the
  source of the point, so its comparison is the identity. The pairing equality
  follows from `awayAdelicWeilAlongHomBilinearMap_baseChange`.
* `regularAwayPath` adapts `AwayFrame.pathEquiv` of
  `HarrisKottwitzPrimeLocalFramePath` to these frames. It uses transport for
  rational homomorphisms and the rational geometric Weil pairing, assuming
  that every level prime to $p$ is invertible on the base.
* On a connected locally noetherian base, `regularAwaySpecialize` chooses a
  path between the given geometric presentations of two points. This yields
  a frame equivalence without asserting independence of the path.
