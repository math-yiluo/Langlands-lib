# Inducing conjugate lifts in corresponding chambers

Let $M,N$ realize conjugate normalizer lifts $p,q$ for a group of inner type.
`ConjugateInductionStatement` asserts the existence of an induced model for $q$
at the Levi and exponent of $N$ that is unitarily equivalent to $M$.
`EllipticRealization.EquivalentIn` requires the same isometry for the ordinary
action and the extended twisted action at every point.

`EllipticRealization.ChamberModel` allows any regular chamber at the Levi of $N$.
The adjoint action of the point of $q$ must carry the source nilradical subgroup
onto the target one. The point operator is positive transport followed by a unitary
ordinary intertwiner specializing strongly along all imaginary lines, as in
`NormalizerLift.IsLimitInduced`. The comparison leaves the choice of that
intertwiner free. It does not identify this operator with the one chosen in $N$.

This is a derived equivariance assertion for the induction used in
Mœglin–Waldspurger IV.1.2, p. 429, and Waldspurger, *La formule des traces
locale tordue*, §2.8, pp. 40–41. Conjugating both parabolics transports the
ordinary intertwiner. The Levi translation in `NormalizerLift.Conjugate` becomes
a translation on the induced space. The factor $\omega(g^{-1})$ there is the
one for left translation, as explained in the errata note on Waldspurger's
formula. It cancels the factor from the right covariance of the extended operator.
