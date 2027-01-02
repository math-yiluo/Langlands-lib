# Inertia reversals for the geometric frame

For a pinned frame take the twisted rationality condition on the
endoscopic argument, with the central correction of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§1.10–1.11 and §2.1.
The explicit term is the one indexed by indivisible restricted root
orbits in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.2.2, pp. 32–33.

Assume `OrbitMatch` over a nonarchimedean local field of characteristic
zero. `fixed_norm` uses the rationality of the unipotent part to recover
twisted rationality of the torsion part. The discrepancy on the frame
torus projects to the pinning cocycle, which every orbit norm kills.
Evaluating the same norm on the torsion point and its Galois translate
therefore gives the same value.

Use `Evaluations` at the frame logarithm for a chart in the frame
coordinates, over a normed Galois splitting extension inside the
separable closure. If an automorphism reverses the restricted root,
it negates the norm character. Scalar extension and `fixed_norm` show
that the automorphism inverts the embedded torsion value. If this is
an inertia reversal, inertia also fixes this value because its order
is prime to the residue characteristic. Injectivity of the embedding
then gives the two possibilities \(1,-1\) in the individual root field.

Suppose the splitting field is finite with the spectral norm, the
residue characteristic exceeds two, and the signed data are chosen
using an auxiliary regular evaluation and a dual parameter as in
`DiagramShiftSigns`. `inertiaProduct` multiplies the characters of
`RestrictedRootCase.adaptedArgument` over the inertia reversals.
Substitution of the two possible signs into `RootShift.residual`
identifies this product with the leading constant times the type three
correction associated with Waldspurger's *Errata*, §2.

For `explicit_eq`, also assume completeness, continuity of the
structure map, basedness of the twist, a lift of the original pinning,
`DiagramTwistedSupportStatement`, ambient regularity, the group bound
on the endoscopic group, and preservation of the restricted roots by
the geometric chart action. The characters are tame and trivial on
nonzero arguments for asymmetric indices. Thus `Evaluations.corrected`
applies. Restoring the nonzero type three correction gives the original
explicit factor as `inertiaProduct` times the linear product over
`LieIndex`. The implicit transfer pairing is a separate calculation.
