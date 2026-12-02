# The Hasse principle for reductive groups over ℚ

`Langlands.GroupScheme.rationalReductiveHassePrinciple` proves
`Langlands.GroupScheme.RationalReductiveHassePrincipleStatement`. For a connected
reductive group over ℚ with simply connected derived subgroup, the Hasse
principle for `H¹` of the quotient torus implies the Hasse principle for
`H¹` of the group. The statement expresses injectivity on cohomology by
comparing cocycles on each finite separable field cover and its pullbacks to
all completions. [Statement](RationalReductiveHassePrincipleStatement.md)

The proof applies `rationalReductiveHassePrincipleReduction`, which implements
the quotient and twisting argument using real detection of trivial cocycles
for simply connected groups and density of rational points for tori.
[Reduction](RationalReductiveHassePrincipleReduction.md)

For real detection, `numberFieldSimplyConnectedGaloisHasseKernel_of_absolute`
passes from the Hasse kernel for absolutely almost simple simply connected
groups to the one for simply connected groups over number fields.
`simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel` then gives
real-place injectivity. Specialize it to ℚ and compare a cocycle `ξ` to
`Cocycle.coboundary 1` on the same cover. The type of infinite places of ℚ
is a subsingleton, so the real-place comparison is on the pullback to
`Rat.infinitePlace.Completion` with the completion algebra structure used
by the reduction. Both cocycles there are trivial and hence cohomologous.
Injectivity gives a global twist of `ξ` with the values of the identity
coboundary. `Cocycle.IsTrivial.of_twist` then gives triviality of `ξ`.
[Absolutely almost simple Hasse kernel](NumberFieldAbsolutelyAlmostSimpleHasseKernelProof.md),
[passage to simply connected groups](SimplyConnectedHasseAbsolute.md),
[real-place injectivity reduction](SimplyConnectedRealPlacesKernelReduction.md)

For density, `IsTorus.smooth` and `IsTorus.connectedSpace` give the
hypotheses of `realApproximation` for the affine torus in the reduction.
[Real approximation](RealApproximationProof.md),
[geometry of tori](../Torus/Geometry.md)

The source is J. S. Milne, *Algebraic Groups* (2017), Theorem 25.71,
printed p. 565, source ID `milne-2017-algebraic-groups`, SHA-256
`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
