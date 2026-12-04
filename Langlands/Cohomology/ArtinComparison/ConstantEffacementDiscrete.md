# Local effacement on smooth complex schemes of relative dimension zero

`ConstantLocalEffacementAt Y R M q y` (from `ConstantEffacement`) says that
every class in \(H^{q+1}(Y(\mathbf C), M)\) with constant coefficients,
computed as the derived evaluation at the identity étale object, is killed
on some étale object of \(Y\) with a complex point over \(y\).

- `constantLocalEffacementAt_discrete`: if the complex point space
  \(Y(\mathbf C)\) is discrete, this holds for every module \(M\), every
  \(q\) and every point, with the identity refinement. Through
  `cohomologyOnIdentityEtaleObjectIso` the class lies in ordinary
  cohomology of \(Y(\mathbf C)\) in positive degree, which vanishes by
  `isZero_ordinaryCohomology_succ_of_discrete`.
- `discreteTopology_complexPoints_of_smoothOfRelativeDimension_zero`: if
  \(Y\) is smooth of relative dimension \(0\) over \(\mathbf C\), then
  \(Y \to \operatorname{Spec}\mathbf C\) is étale, so its map of complex points
  is a local homeomorphism to the one-point space and \(Y(\mathbf C)\) is
  discrete.
- `constantLocalEffacementAt_of_smoothOfRelativeDimension_zero` combines
  the two: on a complex scheme smooth of relative dimension zero, positive
  degree constant classes are locally effaced.

This is the base case of the induction on relative dimension in the proof
of SGA 4, Exposé XI, Lemme 4.5 (`sga4-1973-tome3-deligne-xvii-original-scan`,
printed pp. 75–77, PDF pp. 78–80).
