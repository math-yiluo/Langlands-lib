# The norm and multiplier homomorphism

Let \(F/k\) be finite, \(E/F\) separable quadratic, and \(B\) central
simple over \(E\). Let \(\sigma\) be a \(k\)-linear involution of \(B\)
whose \(F\)-linear realization \(\tau\) restricts to quadratic conjugation
on \(E\). A finite \(k\)-basis of \(B\) gives the affine similitude group
scheme `SchemeModel.groupScheme`.

The point equivalences for that scheme and
`restrictedNormMultiplierGroupScheme` turn `restrictedNormMultiplierMap`
into a homomorphism between their \(T\)-points. Naturality of the point
equivalences and of reduced norm and multiplier makes this a natural
family in \(T\). The Yoneda construction `GroupScheme.homOfPoints`
gives `restrictedNormMultiplierHom`. The lemma
`restrictedNormMultiplierHom_points` computes its effect on points.

`restrictedNormMultiplierKernelPointsEquiv` uses the point equivalence
for the group-scheme kernel. Under `SchemeModel.pointsEquiv`, membership
in the resulting point kernel is equivalent to membership in the
kernel of `restrictedNormMultiplierMap`. Applying
`specialUnitaryEquivRestrictedNormMultiplierKernel` gives the special
unitary points over \(F\otimes_k\Gamma(T,\mathcal O_T)\).

For a simple finite-dimensional rational algebra with a second-kind
involution, `rationalNormMultiplierHom` and
`rationalTwistNormMultiplierHom` specialize this construction to the
original involution and a hermitian twist, using the same fixed field,
center, and reduced degree for their target scheme.
