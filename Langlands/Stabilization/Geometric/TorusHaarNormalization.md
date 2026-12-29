# Product normalization for a torus

For the toral Levi case of the regular products in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.11)–(3.12′), let the global group have a single component and let that component be a torus. The central torus, its character and the geometric test space remain arbitrary.

`DistributionBasis.torus_normalization_iff` characterizes existence of a regular normalization by two conditions on the given basis. The stably null space is zero, and at every point of the central height domain the orbital vector for its class acts by a nonzero scalar multiple of evaluation there (`TorusValues`). Necessity follows from the integral computation and reconstruction in `TorusOrbitalValues`.

For sufficiency, commutativity makes each centralizer quotient a singleton. `OrbitalLift.torus_unit` gives its unit point mass, using the identity of every right translation to verify invariance. Every test is integrable against this measure and its orbital integral is point evaluation. Inverting the scalar in `TorusValues` therefore realizes each individual basis ratio. The stable class of every point contains just its one orbit. Hence vanishing of the regular stable sums forces the test to vanish pointwise, and the regular kernel is zero.

`TorusValues.normalization` now uses the singleton case of `normalization_of_translates`. This gives all the translated ratios and the product normalization for any Haar family with `RegularImages`, with the offset specified separately for each stable class. Existence of such a family follows from `nonempty_complete`. The criterion concerns orbital coordinates. It does not restrict other vectors that may appear in the distribution basis.
