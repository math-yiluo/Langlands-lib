# Detecting the degree of a transferable class

Fix a local family `Z`, row laws `R`, compatible Levi and symmetry data
`C`, and a grading `A`. For a class in `Z.transferDomain`, the condition
`sourceBelow R n` means that every constant term of degree at least
$n$ vanishes. The corresponding condition `targetBelow R n` on a
simultaneous tuple tests each coordinate labelled by a proper Levi of
such a degree. In particular the target condition leaves elliptic
coordinates unconstrained except for the simultaneous equations.

`targetBelow_iff` proves that the preimage of the target step under
`domainTransfer` is exactly the source step. The forward calculation
from source to target uses `domainTransfer_zero_of_constant`. Detection
in the other direction uses two hypotheses.

* `SourceSeparation` places the leading representative constant terms in
  `A.cusp` and lets their vanishing lower the degree bound. `AtDegree n`
  indexes the representatives of degree $n$.
* `GenericDetection` detects each class in the given proper cuspidal
  subspace by the lower matching equations against zero on dense open
  sets. The sets can depend on the coordinate.

To descend one step, apply `simultaneous_generic` to each coordinate of a
leading representative. Its target is zero by the assumed target bound,
so the second hypothesis kills the representative constant term. The
first hypothesis lowers the source bound. Induct from a uniform bound on
degrees down to the specified step. This proof needs neither lifts nor
transfer maps on the proper Levis.

`domainProjection_injective` also assumes elliptic inversion. A difference
with zero elliptic projection has zero simultaneous tuple by coverage.
The step at $n=0$ makes the difference cuspidal, so `domainCusp_detect`
finishes the proof.

This adapts the filtration in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.2, p. 76 and I.4.11(i)–I.4.12,
pp. 95–97, to the subspace where elliptic row solutions exist. The
separation and inversion inputs are hypotheses. These results do not
assert existence on every test.
