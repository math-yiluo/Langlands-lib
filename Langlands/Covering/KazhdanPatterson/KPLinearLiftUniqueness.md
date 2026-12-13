# Uniqueness of essentially square-integrable linear lifts

The theorem `kpLinearLiftUniqueness` proves
`KPLinearLiftUniquenessStatement`. The argument
follows J. Zou, *Local metaplectic correspondence and applications*, §3.1,
equation (3.2) on p. 9 and Remark 3.3 on p. 10, for the full group
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).

## Comparing the two lifts

Take \(x\) and \(x^n\) regular elliptic. The two lift identities supply character
values for the cover at \(x^*\) and for the two linear representations at \(x\).
`IsKPCharacterLift.elliptic` specializes the formula in `KPEllipticPowerFibre`
to the twisted Steinberg construction using `kpEllipticStarScalar`, which
shows that multiplying \(x\) by a scalar in \(\mu_n(F)\) leaves \(x^*\) unchanged.
Apply this formula twice with the same cover character value. Since each scalar
character is trivial on \(\mu_n(F)\), this yields
\[
 C^{-1}n\Delta(x)\theta_{\pi_1}(x)
 = C^{-1}n\Delta(x)\theta_{\pi_2}(x).
\]
The lift constant \(C\) is positive and \(n\) is nonzero. The determinant formula
for the ordinary Weyl differential gives a nonzero discriminant at a regular
semisimple element. Taking the square root of its normalized absolute value gives
`kpWeylDiscriminantFactor_pos`. Cancelling the common factors produces equality
of the two linear character values.

## Passing to all elliptic tests

`kp_separation_of_elliptic_power` works directly with character distributions for
a fixed Haar measure. At each point of the support of an elliptic test function,
choose local character values for the two representations. Their neighbourhoods
intersect in an open neighbourhood of the point. Intersect again with the regular
elliptic locus and use `exists_kp_elliptic_pow_mem` to find a point there whose
\(n\)-th power is regular elliptic. The common character value at that point
identifies the two original local values by uniqueness. Local comparison on the
support now gives equality of the distributions on the test function.

Finally, `ellipticDiscreteTraceSeparation` compares the first representation with
the singleton family consisting of the second, with coefficient one. This yields
an equivalence without assuming equality of the two central characters.
