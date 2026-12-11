# Covering torus continuations at conjugate compacts

`coverTorusIntertwiningCompactConjugation` transports a common-domain
continuation from the Iwasawa compact \(L=\pi(b)^{-1}K\pi(b)\) to \(K\).
The domain and regular chamber condition are the same. The statement
applies to all target parabolic presentations and lifts in
`CoverTorusIntertwiningContinuationOn`.

At \(L\) the proof uses the input \(e\mapsto\phi(eb^{-1})\), which is
smooth and compact finite by `coverSmoothTorusRightTranslation` and
`IsInfiniteSubgroupFinite.rightTranslate_conjInv`. It then evaluates
the continuation at \(eb\) and multiplies by
\[
\exp\!\left(-\langle\lambda,H_{P,L}(\pi b)\rangle
          +\langle w\lambda,H_{Q,L}(\pi b)\rangle\right).
\]
The exponent is complex linear, so `IsMeromorphicInCoordinatesOn.mul_exp`
keeps the original domain. The chamber identity follows from
`coverIntertwiningConjugateCompact`. For a fixed parameter on the domain,
the scalar multiple of the right translated value is a smooth section
by the same section transport at the target parabolic.
