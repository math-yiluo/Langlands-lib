# Weyl-transported exponents on the target split component

`StandardBruhatConstantTermData.targetSplitWeylParameter` starts with a
parameter of the source intersection parabolic. It transports the
parameter by the cell's Levi conjugation, then restricts it to the
positive split component of the full target using
`nestedSplitParameter`. If the source parameter is itself a restriction
from the full inducing parabolic, the result agrees with
`targetWeylParameter`.

`BruhatSplitLogPairingStatement` gives the real pairing at a positive
target split point whose ambient image is that of a given torus point.
The proof lifts the target split point to the target intersection.
The torus point has the same image there by injectivity of the
parabolic immersion on adelic points. The two character values agree
by the evaluation law for `nestedSplitParameter` and functoriality
of parameter restriction. Taking norms gives equality of the
exponentials of the real pairings. Finally,
`eisensteinAmbientWeylParameter` identifies the real torus restriction
after Levi conjugation with the ambient Weyl action of the same
representative. This yields the real pairing with the logarithm of the
torus point.

The module implements the restriction of \(w(\lambda+\mu)\) to the
target split component in Lapid (13). The comparison applies to any
source-intersection parameter. For the normalized exponent in Delorme
(4.4), it allows its real part to be evaluated in the simple-root
coordinates of the Siegel torus.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), (13), pp. 322–323.
- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.2) and (4.4), pp. 16–17.
