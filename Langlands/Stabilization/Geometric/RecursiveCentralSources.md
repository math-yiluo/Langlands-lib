# Transport of the elliptic sources by recursion

This is a sufficient criterion for the source compatibility in the
central argument of Arthur, *A stable trace formula III*, Lemma 2.1,
pp. 16–18. It uses the recursive definition of the elliptic ranges in
*A stable trace formula I*, §7. It applies at the original place set,
including the case of archimedean places alone.

`CoefficientSystem.CentralActions` supplies Hecke tests and, at each
setting, a self-transport of the distribution bases for each rational
central element bounded outside the place set. Its map on parts and on
ordinary orbital labels must agree with multiplication by that element.
The map on tests must invert pullback. The invariant elliptic input is
unchanged and on each proper auxiliary group there must be a lift of the
shift respecting the image map and admissibility of stable labels. These
are input compatibility and normalization conditions. In particular they
apply to every bounded representative, and the lift need not be unique.
No group law on the chosen self-transports is needed.

`shifts` and `realizes` give the family and realization used for the
coefficient covariance theorem. `ordinary` transports ordinary elliptic
membership using boundedness and ellipticity under central multiplication.
`BasisTransport.inverse_ne` pulls an ordinary basis vector back to its
original block and compares its coordinates in the extended basis. Thus
a nonzero inverse transfer coordinate stays nonzero.

`extended` now proves preservation of the entire extended elliptic set by
induction on the group rank used by `coefficientInduction`. In the first
branch of the definition the two preceding observations suffice. In the
proper branch the solution identifies the source label with a stable
elliptic label of the smaller setting. The induction hypothesis transports
ellipticity, and the restriction of the lifted basis transport to the
stable subset supplies stability. The image equation then gives the desired
label. This works before any coefficient support restriction.

`proper` uses the result on an auxiliary group to produce a source for the
translated image. `sources` evaluates both matched transfer equations and
uses the test identity to obtain the proper functional relation with
scalar one. The orbital relation follows from the orbital label and test
normalizations. `Resolved.CaseInputs.shifts` uses this proof to obtain
`ShiftInputs` for every case of the resolved system. It retains the
assumptions on the character, the two regular normalizations in the
quasi-split case, transfer matching, and the quotient hypotheses of
`HeckeShiftRealization`.
